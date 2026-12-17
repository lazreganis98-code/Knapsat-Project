// knapsack_exhaustive.cpp
// Recherche exhaustive 0/1 sur tous les dossiers
// Aucune coupure artificielle sur n : lance TIMEOUT / MEMORY_LIMIT uniquement si la limite reelle est depassee.
// Enregistre les resultats dans : <prefix>\PR_KNAP\Code+Dataset+Results\Results\EXHAUSTIVE

#include <algorithm>
#include <chrono>
#include <climits>
#include <cerrno>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <limits>
#include <new>
#include <queue>
#include <set>
#include <sstream>
#include <stack>
#include <string>
#include <unordered_map>
#include <vector>

#ifdef __linux__
#include <dirent.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
#elif defined(_WIN32)
#include <windows.h>
#include <psapi.h>
#ifdef ERROR
#undef ERROR
#endif
#endif

using namespace std;

// ---------------- User configuration ----------------
string datasetRoot = "";
string outputFile = "knapsack_results.csv";
string metricsFile = "temp_nb_exhaustive.csv";
string summaryFile = "summary_exhaustive.csv";
const int REPETITIONS = 10;
const int MAX_BITMASK_ITEMS = 63;
const int TIMEOUT_SECONDS = 4800;
const size_t MEMORY_LIMIT_MB = 1024;

// Constant output path after user prefix
const char* RESULTS_RELATIVE = "PR_KNAP\\Code+Dataset+Results\\Results";
const char* ALGO_SUBDIR      = "EXHAUSTIVE";
// -----------------------------------------------------

struct Item { int index; long long weight, profit; };
struct Instance { string id, family; int n = 0; long long capacity = 0; vector<Item> items; };
struct State { int level; long long weight, profit; uint64_t mask; };
struct Solution { long long profit = 0, weight = 0; uint64_t mask = 0; };
enum class Status { OK, TIMEOUT, MEMORY_LIMIT, RUN_ERROR, UNSUPPORTED_N, NOT_PROCESSED };

const char* statusName(Status s) {
    switch (s) {
        case Status::OK: return "OK";
        case Status::TIMEOUT: return "TIMEOUT";
        case Status::MEMORY_LIMIT: return "MEMORY_LIMIT";
        case Status::UNSUPPORTED_N: return "UNSUPPORTED_N";
        case Status::NOT_PROCESSED: return "NOT_PROCESSED";
        default: return "ERROR";
    }
}

struct TimeoutExceeded {
    string reason;
    explicit TimeoutExceeded(string r) : reason(move(r)) {}
};

static chrono::steady_clock::time_point g_deadline;
static unsigned long long g_timeCheckCounter = 0;

inline void checkCooperativeDeadline() {
    if ((++g_timeCheckCounter & 0x3FFFULL) == 0ULL) {
        if (chrono::steady_clock::now() > g_deadline) {
            throw TimeoutExceeded("delai TIMEOUT_SECONDS depasse pendant l'exploration");
        }
    }
}

#ifdef _WIN32
static double currentPeakMemoryMBWin() {
    PROCESS_MEMORY_COUNTERS_EX pmc{};
    pmc.cb = sizeof(pmc);
    if (GetProcessMemoryInfo(GetCurrentProcess(), (PROCESS_MEMORY_COUNTERS*)&pmc, sizeof(pmc))) {
        return (double)pmc.PeakWorkingSetSize / (1024.0 * 1024.0);
    }
    return 0.0;
}
#endif

string trim(string s) {
    while (!s.empty() && (s.back() == '\r' || s.back() == '\n' || s.back() == ' ' || s.back() == '\t')) s.pop_back();
    size_t p = s.find_first_not_of(" \t");
    return p == string::npos ? "" : s.substr(p);
}

string trimPath(string p) {
    while (!p.empty() && (p.front() == ' ' || p.front() == '\t' || p.front() == '"')) p.erase(p.begin());
    while (!p.empty() && (p.back() == '/' || p.back() == '\\' || p.back() == ' ' ||
                          p.back() == '\t' || p.back() == '\r' || p.back() == '\n' || p.back() == '"'))
        p.pop_back();
    return p;
}

string joinPath(const string& a, const string& b, char sep) {
    if (a.empty()) return b;
    if (b.empty()) return a;
    string left = a, right = b;
    while (!left.empty() && (left.back() == '\\' || left.back() == '/')) left.pop_back();
    while (!right.empty() && (right.front() == '\\' || right.front() == '/')) right.erase(right.begin());
    for (char& c : right) {
        if (c == '\\' || c == '/') c = sep;
    }
    return left + sep + right;
}

void createDirsRecursive(const string& path) {
    if (path.empty()) return;
    string cur;
    for (size_t i = 0; i < path.size(); ++i) {
        char c = path[i];
        cur.push_back(c);
        if (c == '\\' || c == '/') {
            if (cur.size() == 3 && cur[1] == ':') continue;
            if (cur.size() == 1) continue;
#ifdef _WIN32
            CreateDirectoryA(cur.c_str(), nullptr);
#else
            mkdir(cur.c_str(), 0755);
#endif
        }
    }
#ifdef _WIN32
    CreateDirectoryA(path.c_str(), nullptr);
#else
    mkdir(path.c_str(), 0755);
#endif
}

string buildOutputDir(const string& inputDir, const string& prefixArg, char sep) {
    string prefix = trimPath(prefixArg);
    if (prefix.empty()) {
        size_t pos = inputDir.find("PR_KNAP");
        if (pos != string::npos) {
            prefix = trimPath(inputDir.substr(0, pos));
        }
    }
    if (!prefix.empty()) {
        string resultsBase = joinPath(prefix, RESULTS_RELATIVE, sep);
        return joinPath(resultsBase, ALGO_SUBDIR, sep);
    }
    return inputDir.empty() ? string(".") : inputDir;
}

vector<string> parseCSV(string line) {
    if (!line.empty() && line.back() == '\r') line.pop_back();
    if (line.size() >= 3 && (unsigned char)line[0] == 0xEF &&
        (unsigned char)line[1] == 0xBB && (unsigned char)line[2] == 0xBF) line.erase(0, 3);
    char sep = (line.find(',') == string::npos && line.find(';') != string::npos) ? ';' : ',';
    vector<string> out;
    string field;
    bool quoted = false;
    for (size_t i = 0; i < line.size(); ++i) {
        char c = line[i];
        if (c == '"') {
            if (quoted && i + 1 < line.size() && line[i + 1] == '"') { field += '"'; ++i; }
            else quoted = !quoted;
        } else if (c == sep && !quoted) {
            out.push_back(trim(field));
            field.clear();
        } else {
            field += c;
        }
    }
    if (quoted) throw runtime_error("Unclosed quote in CSV row");
    out.push_back(trim(field));
    return out;
}

string csvEscape(const string& s) {
    if (s.find_first_of(",\"\n\r") == string::npos) return s;
    string r = "\"";
    for (char c : s) { if (c == '"') r += '"'; r += c; }
    return r + '"';
}

void updateBest(Solution& b, const State& s) {
    if (s.profit > b.profit ||
        (s.profit == b.profit && s.weight < b.weight) ||
        (s.profit == b.profit && s.weight == b.weight && s.mask < b.mask)) {
        b = {s.profit, s.weight, s.mask};
    }
}

Solution solveDFSRecursive(const vector<Item>& a, long long cap) {
    Solution best;
    function<void(int, long long, long long, uint64_t)> dfs = [&](int i, long long w, long long p, uint64_t m) {
        checkCooperativeDeadline();
        if (w > cap) return;
        updateBest(best, {i, w, p, m});
        if (i == (int)a.size()) return;
        dfs(i + 1, w, p, m);
        if (a[i].weight <= cap - w) {
            dfs(i + 1, w + a[i].weight, p + a[i].profit, m | (uint64_t(1) << i));
        }
    };
    dfs(0, 0, 0, 0);
    return best;
}

Solution solveDFSIterative(const vector<Item>& a, long long cap) {
    Solution best;
    stack<State> st;
    st.push({0, 0, 0, 0});
    while (!st.empty()) {
        checkCooperativeDeadline();
        State s = st.top();
        st.pop();
        updateBest(best, s);
        if (s.level == (int)a.size()) continue;
        int i = s.level;
        st.push({i + 1, s.weight, s.profit, s.mask});
        if (a[i].weight <= cap - s.weight) {
            st.push({i + 1, s.weight + a[i].weight, s.profit + a[i].profit, s.mask | (uint64_t(1) << i)});
        }
    }
    return best;
}

Solution solveBFSIterative(const vector<Item>& a, long long cap) {
    Solution best;
    queue<State> q;
    q.push({0, 0, 0, 0});
    while (!q.empty()) {
        checkCooperativeDeadline();
        State s = q.front();
        q.pop();
        updateBest(best, s);
        if (s.level == (int)a.size()) continue;
        int i = s.level;
        q.push({i + 1, s.weight, s.profit, s.mask});
        if (a[i].weight <= cap - s.weight) {
            q.push({i + 1, s.weight + a[i].weight, s.profit + a[i].profit, s.mask | (uint64_t(1) << i)});
        }
    }
    return best;
}

using Solver = Solution(*)(const vector<Item>&, long long);
struct RunResult {
    Status status = Status::RUN_ERROR;
    string reason;
    Solution sol;
    double ms = 0.0, peakMB = 0.0, extraMB = 0.0;
};

bool verify(const Instance& in, const Solution& s) {
    long long w = 0, p = 0;
    for (size_t i = 0; i < in.items.size(); ++i) {
        if (s.mask & (uint64_t(1) << i)) {
            if (in.items[i].weight > LLONG_MAX - w || in.items[i].profit > LLONG_MAX - p) return false;
            w += in.items[i].weight;
            p += in.items[i].profit;
        }
    }
    return w == s.weight && p == s.profit && w <= in.capacity;
}

string selected(const Instance& in, uint64_t mask) {
    string s;
    for (size_t i = 0; i < in.items.size(); ++i) {
        if (mask & (uint64_t(1) << i)) {
            if (!s.empty()) s += ';';
            s += to_string(in.items[i].index);
        }
    }
    return s.empty() ? "none" : s;
}

#ifdef __linux__
RunResult executeIsolated(const Instance& in, Solver solver,
                          chrono::steady_clock::time_point groupDeadline) {
    RunResult result;

    int fd[2];
    if (pipe(fd) != 0) {
        result.reason = "pipe failed";
        return result;
    }
    pid_t pid = fork();
    if (pid < 0) {
        close(fd[0]);
        close(fd[1]);
        result.reason = "fork failed";
        return result;
    }
    if (pid == 0) {
        close(fd[0]);
        alarm(TIMEOUT_SECONDS);
        struct rlimit lim;
        lim.rlim_cur = lim.rlim_max = MEMORY_LIMIT_MB * 1024ULL * 1024ULL;
        setrlimit(RLIMIT_AS, &lim);
        struct Payload {
            int status;
            Solution sol;
            double ms;
            double baselinePeakMB;
            char reason[160];
        } payload{};
        struct rusage beforeUsage{};
        getrusage(RUSAGE_SELF, &beforeUsage);
        payload.baselinePeakMB = beforeUsage.ru_maxrss / 1024.0;
        g_deadline = groupDeadline;
        try {
            auto start = chrono::steady_clock::now();
            payload.sol = solver(in.items, in.capacity);
            auto end = chrono::steady_clock::now();
            payload.ms = chrono::duration<double, milli>(end - start).count();
            if (verify(in, payload.sol)) payload.status = 0;
            else {
                payload.status = 3;
                snprintf(payload.reason, sizeof(payload.reason), "verification failed");
            }
        } catch (const TimeoutExceeded& ex) {
            payload.status = 4;
            snprintf(payload.reason, sizeof(payload.reason), "%s", ex.reason.c_str());
        } catch (const bad_alloc&) {
            payload.status = 2;
            snprintf(payload.reason, sizeof(payload.reason), "bad_alloc memory limit");
        } catch (...) {
            payload.status = 3;
            snprintf(payload.reason, sizeof(payload.reason), "unexpected exception");
        }
        (void)!write(fd[1], &payload, sizeof(payload));
        close(fd[1]);
        _exit(payload.status == 0 ? 0 : 1);
    }

    close(fd[1]);
    int childStatus = 0;
    struct rusage usage{};
    pid_t waited;
    while (true) {
        waited = wait4(pid, &childStatus, WNOHANG, &usage);
        if (waited == pid) break;
        if (waited < 0 && errno != EINTR) {
            close(fd[0]);
            result.reason = "wait4 error";
            return result;
        }
        if (chrono::steady_clock::now() >= groupDeadline) {
            kill(pid, SIGKILL);
            do { waited = wait4(pid, &childStatus, 0, &usage); } while (waited < 0 && errno == EINTR);
            result.status = Status::TIMEOUT;
            result.reason = "group deadline reached";
            close(fd[0]);
            return result;
        }
        usleep(1000);
    }

    if (WIFSIGNALED(childStatus) && WTERMSIG(childStatus) == SIGALRM) {
        result.status = Status::TIMEOUT;
        result.reason = "SIGALRM timeout exceeded";
        close(fd[0]);
        return result;
    }

    struct Payload {
        int status;
        Solution sol;
        double ms;
        double baselinePeakMB;
        char reason[160];
    } payload{};
    ssize_t got = read(fd[0], &payload, sizeof(payload));
    close(fd[0]);
    result.peakMB = usage.ru_maxrss / 1024.0;
    result.extraMB = (got == (ssize_t)sizeof(payload)) ? max(0.0, result.peakMB - payload.baselinePeakMB) : 0.0;

    if (WIFSIGNALED(childStatus) && WTERMSIG(childStatus) == SIGKILL) {
        result.status = Status::MEMORY_LIMIT;
        result.reason = "SIGKILL memory limit";
    } else if (WIFSIGNALED(childStatus)) {
        result.status = Status::RUN_ERROR;
        result.reason = "terminated by signal";
    } else if (got != (ssize_t)sizeof(payload) || payload.status != 0) {
        if (payload.status == 4) {
            result.status = Status::TIMEOUT;
            result.reason = payload.reason[0] ? string(payload.reason) : string("timeout exceeded");
        } else if (payload.status == 2) {
            result.status = Status::MEMORY_LIMIT;
            result.reason = payload.reason[0] ? string(payload.reason) : string("memory limit");
        } else {
            result.status = Status::RUN_ERROR;
            result.reason = payload.reason[0] ? string(payload.reason) : string("run error");
        }
    } else {
        result.status = Status::OK;
        result.sol = payload.sol;
        result.ms = payload.ms;
    }
    return result;
}
#else
RunResult executeIsolated(const Instance& in, Solver solver,
                          chrono::steady_clock::time_point groupDeadline) {
    RunResult r;
#ifdef _WIN32
    double beforeMB = currentPeakMemoryMBWin();
#endif
    auto now = chrono::steady_clock::now();
    auto singleLimit = now + chrono::seconds(TIMEOUT_SECONDS);
    g_deadline = (singleLimit < groupDeadline) ? singleLimit : groupDeadline;
    if (now >= g_deadline) {
        r.status = Status::TIMEOUT;
        r.reason = "deadline already reached";
        return r;
    }
    try {
        auto a = chrono::steady_clock::now();
        r.sol = solver(in.items, in.capacity);
        auto b = chrono::steady_clock::now();
        r.ms = chrono::duration<double, milli>(b - a).count();
        if (chrono::steady_clock::now() > g_deadline || r.ms > TIMEOUT_SECONDS * 1000.0) {
            r.status = Status::TIMEOUT;
            r.reason = "execution exceeded TIMEOUT_SECONDS";
            return r;
        }
        if (verify(in, r.sol)) r.status = Status::OK;
        else {
            r.status = Status::RUN_ERROR;
            r.reason = "verification failed";
        }
    } catch (const TimeoutExceeded& ex) {
        r.status = Status::TIMEOUT;
        r.reason = ex.reason;
    } catch (const bad_alloc&) {
        r.status = Status::MEMORY_LIMIT;
        r.reason = "bad_alloc memory limit";
    } catch (...) {
        r.status = Status::RUN_ERROR;
        r.reason = "unexpected exception";
    }
#ifdef _WIN32
    r.peakMB = currentPeakMemoryMBWin();
    r.extraMB = max(0.0, r.peakMB - beforeMB);
    if (r.peakMB > (double)MEMORY_LIMIT_MB) {
        r.status = Status::MEMORY_LIMIT;
        r.reason = "peak memory exceeded MEMORY_LIMIT_MB";
    }
#endif
    return r;
}
#endif

bool hasCsvPair(const string& dirPath, char sep) {
#ifdef _WIN32
    WIN32_FIND_DATAA fd;
    HANDLE h = FindFirstFileA((dirPath + "\\*.csv").c_str(), &fd);
    if (h == INVALID_HANDLE_VALUE) return false;
    bool hasInst = false, hasItems = false;
    do {
        if (fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) continue;
        string nom = fd.cFileName;
        if (nom.rfind("instances", 0) == 0) hasInst = true;
        if (nom.rfind("items", 0) == 0) hasItems = true;
    } while (FindNextFileA(h, &fd));
    FindClose(h);
    return hasInst && hasItems;
#else
    (void)sep;
    DIR* dir = opendir(dirPath.c_str());
    if (!dir) return false;
    bool hasInst = false, hasItems = false;
    struct dirent* ent;
    while ((ent = readdir(dir)) != nullptr) {
        string nom = ent->d_name;
        if (nom.size() < 4 || nom.substr(nom.size() - 4) != ".csv") continue;
        if (nom.rfind("instances", 0) == 0) hasInst = true;
        if (nom.rfind("items", 0) == 0) hasItems = true;
    }
    closedir(dir);
    return hasInst && hasItems;
#endif
}

void collectDirsRecursive(const string& dirPath, char sep, vector<string>& outDirs) {
    if (hasCsvPair(dirPath, sep)) outDirs.push_back(dirPath);
#ifdef _WIN32
    WIN32_FIND_DATAA fd;
    HANDLE h = FindFirstFileA((dirPath + "\\*").c_str(), &fd);
    if (h != INVALID_HANDLE_VALUE) {
        do {
            if (!(fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY)) continue;
            string nom = fd.cFileName;
            if (nom == "." || nom == "..") continue;
            collectDirsRecursive(dirPath + sep + nom, sep, outDirs);
        } while (FindNextFileA(h, &fd));
        FindClose(h);
    }
#else
    DIR* dir = opendir(dirPath.c_str());
    if (dir) {
        struct dirent* ent;
        while ((ent = readdir(dir)) != nullptr) {
            string nom = ent->d_name;
            if (nom == "." || nom == "..") continue;
            string sub = dirPath + sep + nom;
            DIR* checkSub = opendir(sub.c_str());
            if (checkSub) {
                closedir(checkSub);
                collectDirsRecursive(sub, sep, outDirs);
            }
        }
        closedir(dir);
    }
#endif
}

void loadInstancesFromDir(const string& dirPath, char sep, unordered_map<string, Instance>& instMap, bool readItems) {
#ifdef _WIN32
    WIN32_FIND_DATAA fd;
    HANDLE h = FindFirstFileA((dirPath + "\\*.csv").c_str(), &fd);
    if (h == INVALID_HANDLE_VALUE) return;
    vector<string> files;
    do {
        if (!(fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY)) {
            files.push_back(dirPath + sep + fd.cFileName);
        }
    } while (FindNextFileA(h, &fd));
    FindClose(h);
#else
    DIR* dir = opendir(dirPath.c_str());
    if (!dir) return;
    vector<string> files;
    struct dirent* ent;
    while ((ent = readdir(dir)) != nullptr) {
        string nom = ent->d_name;
        if (nom.size() >= 4 && nom.substr(nom.size() - 4) == ".csv") {
            files.push_back(dirPath + sep + nom);
        }
    }
    closedir(dir);
#endif
    sort(files.begin(), files.end());

    for (const auto& path : files) {
        string baseName = path.substr(path.find_last_of("/\\") + 1);
        if (!readItems && baseName.rfind("instances", 0) == 0) {
            ifstream fi(path);
            string line;
            if (!getline(fi, line)) continue;
            while (getline(fi, line)) {
                if (trim(line).empty()) continue;
                auto f = parseCSV(line);
                if (f.size() < 5) throw runtime_error("Invalid instances CSV row: " + line);
                Instance x;
                x.id = f[0];
                x.family = f[1];
                x.n = stoi(f[2]);
                x.capacity = stoll(f[4]);
                if (x.n < 0 || x.capacity < 0) throw runtime_error("Negative n/capacity in instance " + x.id);
                if (instMap.count(x.id)) throw runtime_error("Duplicate instance_id: " + x.id);
                instMap.emplace(x.id, move(x));
            }
        } else if (readItems && baseName.rfind("items", 0) == 0) {
            ifstream ft(path);
            string line;
            if (!getline(ft, line)) continue;
            while (getline(ft, line)) {
                if (trim(line).empty()) continue;
                auto f = parseCSV(line);
                if (f.size() < 4) throw runtime_error("Invalid items CSV row: " + line);
                auto it = instMap.find(f[0]);
                if (it == instMap.end()) continue;
                Item x{stoi(f[1]), stoll(f[2]), stoll(f[3])};
                if (x.weight < 0 || x.profit < 0) throw runtime_error("Negative item weight/profit");
                it->second.items.push_back(x);
            }
        }
    }
}

struct SummaryRow {
    int n = 0;
    string family, algo;
    long long total = 0, ok = 0, timeout = 0, memlimit = 0, unsupported = 0, error = 0;
    long double sumTime = 0.0L, sumPeak = 0.0L, sumExtra = 0.0L;
};

int main(int argc, char** argv) {
    string prefixArg = "";
    if (argc > 1) {
        datasetRoot = argv[1];
    } else {
        cout << "Chemin du dossier racine contenant les datasets :\n> ";
        getline(cin, datasetRoot);
    }
    if (argc > 2) prefixArg = argv[2];

    datasetRoot = trimPath(datasetRoot);
    char sep = (datasetRoot.find('\\') != string::npos && datasetRoot.find('/') == string::npos) ? '\\' : '/';
    string base = datasetRoot.empty() ? string(".") : datasetRoot;
    string outDir = buildOutputDir(base, prefixArg, sep);
    createDirsRecursive(outDir);

    string outPath = joinPath(outDir, outputFile, sep);
    string metPath = joinPath(outDir, metricsFile, sep);
    string sumPath = joinPath(outDir, summaryFile, sep);

    cout << "Dossier racine  : " << base << "\n";
    cout << "Dossier sortie  : " << outDir << "\n";
    cout << "Limite temps : " << TIMEOUT_SECONDS << " s | Limite memoire : " << MEMORY_LIMIT_MB << " Mo | aucune coupure sur n\n";

    try {
        vector<string> dirs;
        collectDirsRecursive(base, sep, dirs);
        sort(dirs.begin(), dirs.end());
        dirs.erase(unique(dirs.begin(), dirs.end()), dirs.end());

        unordered_map<string, Instance> instMap;
        for (const auto& d : dirs) loadInstancesFromDir(d, sep, instMap, false);
        for (const auto& d : dirs) loadInstancesFromDir(d, sep, instMap, true);

        vector<Instance> allInstances;
        allInstances.reserve(instMap.size());
        set<int> sizesSet;
        for (auto& kv : instMap) {
            auto& x = kv.second;
            sort(x.items.begin(), x.items.end(), [](const Item& a, const Item& b) { return a.index < b.index; });
            if ((int)x.items.size() != x.n) {
                throw runtime_error("Item count mismatch for " + x.id);
            }
            sizesSet.insert(x.n);
            allInstances.push_back(move(x));
        }
        sort(allInstances.begin(), allInstances.end(), [](const Instance& a, const Instance& b) {
            if (a.n != b.n) return a.n < b.n;
            return a.id < b.id;
        });

        ofstream out(outPath), met(metPath), sumOut(sumPath);
        if (!out || !met || !sumOut) throw runtime_error("Cannot create one or more output files in: " + outDir);

        out << "instance_id,family,n,capacity,algorithm,status,reason,max_profit,total_weight,selected_items\n";
        met << "instance_id,family,n,algorithm,status,reason,runs_completed,runs_requested,mean_time_ms,mean_peak_process_memory_mb,mean_extra_memory_mb\n";
        sumOut << "n,family,algorithm,instances,ok,timeout,memory_limit,unsupported_n,error,avg_time_ms,avg_peak_process_memory_mb,avg_extra_memory_mb\n";

        vector<pair<string, Solver>> algs = {
            {"DFS_recursive", solveDFSRecursive},
            {"DFS_iterative", solveDFSIterative},
            {"BFS_iterative", solveBFSIterative}
        };
        unordered_map<string, SummaryRow> summaries;
        long long ok = 0, failed = 0, unsupported = 0;

        int currentN = -999999;
        auto groupDeadline = chrono::steady_clock::now() + chrono::seconds(TIMEOUT_SECONDS);

        for (const auto& in : allInstances) {
            if (in.n != currentN) {
                currentN = in.n;
                groupDeadline = chrono::steady_clock::now() + chrono::seconds(TIMEOUT_SECONDS);
                cout << "En cours : n=" << currentN << "\n";
            }

            for (auto& alg : algs) {
                Status finalStatus = Status::OK;
                string reason = "";
                Solution canonical;
                bool haveSolution = false;
                int completed = 0;
                long double sumTime = 0.0L, sumPeak = 0.0L, sumExtra = 0.0L;

                try {
                    if (in.n > MAX_BITMASK_ITEMS) {
                        finalStatus = Status::UNSUPPORTED_N;
                        reason = "n exceeds bitmask capacity";
                    } else if (chrono::steady_clock::now() >= groupDeadline) {
                        throw TimeoutExceeded("group deadline reached before run");
                    } else {
                        for (int rep = 0; rep < REPETITIONS; ++rep) {
                            if (chrono::steady_clock::now() >= groupDeadline) {
                                throw TimeoutExceeded("group deadline reached during repetitions");
                            }
                            RunResult r = executeIsolated(in, alg.second, groupDeadline);
                            if (r.status != Status::OK) {
                                finalStatus = r.status;
                                reason = r.reason;
                                break;
                            }
                            if (!verify(in, r.sol)) {
                                finalStatus = Status::RUN_ERROR;
                                reason = "solution verification failed";
                                break;
                            }
                            if (!haveSolution) {
                                canonical = r.sol;
                                haveSolution = true;
                            } else if (r.sol.profit != canonical.profit ||
                                       r.sol.weight != canonical.weight ||
                                       r.sol.mask != canonical.mask) {
                                finalStatus = Status::RUN_ERROR;
                                reason = "inconsistent solution across repetitions";
                                break;
                            }
                            ++completed;
                            sumTime += r.ms;
                            sumPeak += r.peakMB;
                            sumExtra += r.extraMB;
                        }
                    }
                } catch (const TimeoutExceeded& ex) {
                    finalStatus = Status::TIMEOUT;
                    reason = ex.reason;
                }

                double mt = completed ? double(sumTime / completed) : 0.0;
                double mp = completed ? double(sumPeak / completed) : 0.0;
                double me = completed ? double(sumExtra / completed) : 0.0;

                string key = to_string(in.n) + "|" + in.family + "|" + alg.first;
                SummaryRow& sr = summaries[key];
                sr.n = in.n;
                sr.family = in.family;
                sr.algo = alg.first;
                sr.total++;
                if (finalStatus == Status::OK) {
                    sr.ok++;
                    sr.sumTime += mt;
                    sr.sumPeak += mp;
                    sr.sumExtra += me;
                } else if (finalStatus == Status::TIMEOUT) sr.timeout++;
                else if (finalStatus == Status::MEMORY_LIMIT) sr.memlimit++;
                else if (finalStatus == Status::UNSUPPORTED_N) sr.unsupported++;
                else sr.error++;

                met << csvEscape(in.id) << ',' << csvEscape(in.family) << ',' << in.n << ',' << alg.first
                    << ',' << statusName(finalStatus) << ',' << csvEscape(reason) << ',' << completed
                    << ',' << REPETITIONS << ',' << fixed << setprecision(6) << mt << ',' << mp << ',' << me << '\n';

                if (finalStatus == Status::OK && haveSolution) {
                    out << csvEscape(in.id) << ',' << csvEscape(in.family) << ',' << in.n << ',' << in.capacity
                        << ',' << alg.first << ",OK," << csvEscape(reason) << ',' << canonical.profit
                        << ',' << canonical.weight << ',' << csvEscape(selected(in, canonical.mask)) << '\n';
                    ++ok;
                } else {
                    out << csvEscape(in.id) << ',' << csvEscape(in.family) << ',' << in.n << ',' << in.capacity
                        << ',' << alg.first << ',' << statusName(finalStatus) << ',' << csvEscape(reason) << ",,,\n";
                    if (finalStatus == Status::UNSUPPORTED_N) ++unsupported;
                    else ++failed;
                }
            }
            out.flush();
            met.flush();
        }

        vector<string> keys;
        keys.reserve(summaries.size());
        for (const auto& kv : summaries) keys.push_back(kv.first);
        sort(keys.begin(), keys.end());
        for (const auto& k : keys) {
            const SummaryRow& sr = summaries[k];
            double avgT = sr.ok ? double(sr.sumTime / sr.ok) : 0.0;
            double avgP = sr.ok ? double(sr.sumPeak / sr.ok) : 0.0;
            double avgE = sr.ok ? double(sr.sumExtra / sr.ok) : 0.0;
            sumOut << sr.n << ',' << csvEscape(sr.family) << ',' << sr.algo << ',' << sr.total << ',' << sr.ok
                   << ',' << sr.timeout << ',' << sr.memlimit << ',' << sr.unsupported << ',' << sr.error
                   << ',' << fixed << setprecision(6) << avgT << ',' << avgP << ',' << avgE << '\n';
        }

        cout << "Finished. Solution rows: " << ok + failed + unsupported
             << "; OK: " << ok << "; failed: " << failed << "; unsupported_n: " << unsupported << "\n";
        cout << "Results: " << outPath << "\nMetrics: " << metPath << "\nSummary: " << sumPath << "\n";
    } catch (const exception& e) {
        cerr << "Fatal error: " << e.what() << '\n';
        return 1;
    }
    return 0;
}