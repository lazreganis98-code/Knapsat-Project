// dp_knapsack.cpp
// Programmation dynamique 0/1 (Bottom-Up & Top-Down) sur tous les dossiers
// Aucune coupure artificielle sur n : lance TIMEOUT / MEMORY_LIMIT uniquement si la limite reelle est depassee.
// Enregistre les resultats dans : <prefix>\PR_KNAP\Code+Dataset+Results\Results\DP

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <new>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

#ifdef _WIN32
#include <windows.h>
#include <psapi.h>
#else
#include <dirent.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>
#endif

using namespace std;

typedef long long ll;

// ======================= REGLAGES =======================
const double LIMITE_MEMOIRE_MO   = 1024.0;
const bool   ESSAYER_QUAND_MEME  = false;
const double TIMEOUT_SEC         = 60.0;
const int    REPETITIONS_PETITS  = 10;
const int    REPETITIONS_GRANDS  = 3;
const int    SEUIL_N             = 400;    // seuil pour le nombre de repetitions uniquement
const double SEUIL_REPETITION_MS = 5000.0;
const int    PAR_FAMILLE         = 1000;

// Chemin de sortie constant apres le prefixe utilisateur
const char*  RESULTS_RELATIVE    = "PR_KNAP\\Code+Dataset+Results\\Results";
const char*  ALGO_SUBDIR         = "DP";
// ========================================================

struct Objet    { ll idx, poids, profit; };
struct Instance { string id, famille; int n = 0; ll W = 0; vector<Objet> objets; };
struct Resultat { ll valeur = 0; vector<int> choisis; };

struct DepassementTemps {
    string raison;
    explicit DepassementTemps(string r) : raison(move(r)) {}
};

static chrono::steady_clock::time_point g_limite;

void verifierTemps() {
    if (chrono::steady_clock::now() > g_limite) {
        throw DepassementTemps("limite TIMEOUT_SEC depassee pendant le calcul DP");
    }
}

static double memoirePicProcessusMo() {
#ifdef _WIN32
    PROCESS_MEMORY_COUNTERS_EX pmc{};
    pmc.cb = sizeof(pmc);
    if (GetProcessMemoryInfo(GetCurrentProcess(), (PROCESS_MEMORY_COUNTERS*)&pmc, sizeof(pmc))) {
        return (double)pmc.PeakWorkingSetSize / (1024.0 * 1024.0);
    }
    return 0.0;
#else
    struct rusage ru{};
    if (getrusage(RUSAGE_SELF, &ru) == 0) {
#if defined(__APPLE__) || defined(__MACH__)
        return (double)ru.ru_maxrss / (1024.0 * 1024.0);
#else
        return (double)ru.ru_maxrss / 1024.0;
#endif
    }
    return 0.0;
#endif
}

static double g_picMo = 0.0;
void releverMemoire() {
    double m = memoirePicProcessusMo();
    if (m > g_picMo) g_picMo = m;
}

string trim(string s) {
    while (!s.empty() && (s.back() == '\r' || s.back() == '\n' || s.back() == ' ' || s.back() == '\t')) s.pop_back();
    size_t p = s.find_first_not_of(" \t");
    return p == string::npos ? "" : s.substr(p);
}

string nettoyerChemin(string p) {
    while (!p.empty() && (p.front() == ' ' || p.front() == '\t' || p.front() == '"')) p.erase(p.begin());
    while (!p.empty() && (p.back() == ' ' || p.back() == '\t' || p.back() == '"' ||
                          p.back() == '/' || p.back() == '\\' || p.back() == '\r' || p.back() == '\n'))
        p.pop_back();
    return p;
}

string joindreChemin(const string& a, const string& b, char sep) {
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

void creerDossiersRecursif(const string& path) {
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

string construireDossierSortie(const string& inputDir, const string& prefixArg, char sep) {
    string prefix = nettoyerChemin(prefixArg);
    if (prefix.empty()) {
        size_t pos = inputDir.find("PR_KNAP");
        if (pos != string::npos) {
            prefix = nettoyerChemin(inputDir.substr(0, pos));
        }
    }
    if (!prefix.empty()) {
        string resultsBase = joindreChemin(prefix, RESULTS_RELATIVE, sep);
        return joindreChemin(resultsBase, ALGO_SUBDIR, sep);
    }
    return inputDir.empty() ? string(".") : inputDir;
}

string csvEscape(const string& s) {
    if (s.find_first_of(",\"\n\r") == string::npos) return s;
    string out = "\"";
    for (char c : s) { if (c == '"') out += '"'; out += c; }
    return out + '"';
}

vector<string> decouper(string ligne) {
    vector<string> r;
    if (!ligne.empty() && ligne.back() == '\r') ligne.pop_back();
    if (ligne.size() >= 3 && (unsigned char)ligne[0] == 0xEF &&
        (unsigned char)ligne[1] == 0xBB && (unsigned char)ligne[2] == 0xBF) ligne.erase(0, 3);
    char sep = (ligne.find(',') == string::npos && ligne.find(';') != string::npos) ? ';' : ',';
    string champ;
    bool guillemets = false;
    for (size_t i = 0; i < ligne.size(); ++i) {
        char c = ligne[i];
        if (c == '"') {
            if (guillemets && i + 1 < ligne.size() && ligne[i + 1] == '"') { champ += '"'; ++i; }
            else guillemets = !guillemets;
        } else if (c == sep && !guillemets) {
            r.push_back(trim(champ));
            champ.clear();
        } else {
            champ += c;
        }
    }
    r.push_back(trim(champ));
    return r;
}

int colonne(const vector<string>& entete, const string& nom) {
    for (size_t i = 0; i < entete.size(); i++) if (entete[i] == nom) return (int)i;
    return -1;
}

bool trouverFichiersDansDossier(const string& dossier, string& cheminInst, string& cheminObj) {
    cheminInst.clear();
    cheminObj.clear();
#ifdef _WIN32
    WIN32_FIND_DATAA fd;
    HANDLE h = FindFirstFileA((dossier + "\\*.csv").c_str(), &fd);
    if (h == INVALID_HANDLE_VALUE) return false;
    do {
        if (fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) continue;
        string nom = fd.cFileName;
        if (nom.rfind("instances", 0) == 0 && cheminInst.empty()) cheminInst = dossier + "\\" + nom;
        else if (nom.rfind("items", 0) == 0 && cheminObj.empty()) cheminObj = dossier + "\\" + nom;
    } while (FindNextFileA(h, &fd));
    FindClose(h);
#else
    DIR* dir = opendir(dossier.c_str());
    if (!dir) return false;
    struct dirent* ent;
    while ((ent = readdir(dir)) != nullptr) {
        string nom = ent->d_name;
        if (nom.size() < 4 || nom.substr(nom.size() - 4) != ".csv") continue;
        if (nom.rfind("instances", 0) == 0 && cheminInst.empty()) cheminInst = dossier + "/" + nom;
        else if (nom.rfind("items", 0) == 0 && cheminObj.empty()) cheminObj = dossier + "/" + nom;
    }
    closedir(dir);
#endif
    return !cheminInst.empty() && !cheminObj.empty();
}

void collecterDossiersRecursif(const string& dirPath, char sep, vector<string>& outDirs) {
    string inst, obj;
    if (trouverFichiersDansDossier(dirPath, inst, obj)) {
        outDirs.push_back(dirPath);
    }
#ifdef _WIN32
    WIN32_FIND_DATAA fd;
    HANDLE h = FindFirstFileA((dirPath + "\\*").c_str(), &fd);
    if (h != INVALID_HANDLE_VALUE) {
        do {
            if (!(fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY)) continue;
            string nom = fd.cFileName;
            if (nom == "." || nom == "..") continue;
            collecterDossiersRecursif(dirPath + sep + nom, sep, outDirs);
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
                collecterDossiersRecursif(sub, sep, outDirs);
            }
        }
        closedir(dir);
    }
#endif
}

bool chargerDossier(const string& dossier, vector<Instance>& out) {
    string cheminInst, cheminObj;
    if (!trouverFichiersDansDossier(dossier, cheminInst, cheminObj)) return false;
    cout << "  Fichier instances : " << cheminInst << "\n";
    cout << "  Fichier items     : " << cheminObj << "\n";

    ifstream fi(cheminInst.c_str());
    ifstream fo(cheminObj.c_str());
    if (!fi || !fo) return false;

    string ligne;
    if (!getline(fi, ligne)) return false;
    vector<string> h = decouper(ligne);
    int cId = colonne(h, "instance_id"), cFam = colonne(h, "family"), cCap = colonne(h, "capacity");
    int cN  = colonne(h, "n");
    if (cId < 0 || cFam < 0 || cCap < 0) return false;

    unordered_map<string, int> position;
    map<string, int> compteur;
    while (getline(fi, ligne)) {
        if (trim(ligne).empty()) continue;
        vector<string> v = decouper(ligne);
        if (v.size() <= (size_t)cCap) continue;
        string cleFam = v[cFam] + "|" + (cN >= 0 && (size_t)cN < v.size() ? v[cN] : "");
        if (compteur[cleFam] >= PAR_FAMILLE) continue;
        compteur[cleFam]++;
        Instance ins;
        ins.id = v[cId];
        ins.famille = v[cFam];
        ins.W = atoll(v[cCap].c_str());
        if (cN >= 0 && (size_t)cN < v.size()) ins.n = atoi(v[cN].c_str());
        position[ins.id] = (int)out.size();
        out.push_back(move(ins));
    }

    if (!getline(fo, ligne)) return false;
    h = decouper(ligne);
    int oId = colonne(h, "instance_id"), oIdx = colonne(h, "item_index");
    int oW = colonne(h, "weight"), oP = colonne(h, "profit");
    if (oId < 0 || oIdx < 0 || oW < 0 || oP < 0) return false;

    while (getline(fo, ligne)) {
        if (trim(ligne).empty()) continue;
        vector<string> v = decouper(ligne);
        if (v.size() <= (size_t)oP) continue;
        auto it = position.find(v[oId]);
        if (it == position.end()) continue;
        Objet o;
        o.idx = atoll(v[oIdx].c_str());
        o.poids = atoll(v[oW].c_str());
        o.profit = atoll(v[oP].c_str());
        out[it->second].objets.push_back(o);
    }

    for (auto& ins : out) {
        sort(ins.objets.begin(), ins.objets.end(), [](const Objet& a, const Objet& b) { return a.idx < b.idx; });
        if (ins.n == 0) ins.n = (int)ins.objets.size();
    }
    return true;
}

Resultat bottomUp(const vector<Objet>& obj, ll W) {
    int n = (int)obj.size();
    size_t cols = (size_t)W + 1;
    vector<ll> dp((size_t)(n + 1) * cols, 0);
    for (int i = 1; i <= n; i++) {
        verifierTemps();
        const Objet& x = obj[i - 1];
        for (ll c = 0; c <= W; c++) {
            ll meilleur = dp[(size_t)(i - 1) * cols + c];
            if (x.poids <= c) {
                ll t = x.profit + dp[(size_t)(i - 1) * cols + (c - x.poids)];
                if (t > meilleur) meilleur = t;
            }
            dp[(size_t)i * cols + c] = meilleur;
        }
    }
    releverMemoire();
    Resultat r;
    r.valeur = dp[(size_t)n * cols + W];
    ll c = W;
    for (int i = n; i >= 1; i--) {
        if (dp[(size_t)i * cols + c] != dp[(size_t)(i - 1) * cols + c]) {
            r.choisis.push_back(i - 1);
            c -= obj[i - 1].poids;
        }
    }
    return r;
}

struct TopDownRecursif {
    const vector<Objet>* obj;
    size_t cols;
    vector<ll> memo;
    unsigned long long compteur = 0;

    ll resoudre(int i, ll c) {
        if (i <= 0 || c <= 0) return 0;
        if ((++compteur & 0xFFFFULL) == 0ULL) verifierTemps();
        ll& m = memo[(size_t)i * cols + (size_t)c];
        if (m != -1) return m;
        const Objet& x = (*obj)[i - 1];
        ll meilleur = resoudre(i - 1, c);
        if (x.poids <= c) {
            ll t = x.profit + resoudre(i - 1, c - x.poids);
            if (t > meilleur) meilleur = t;
        }
        m = meilleur;
        return m;
    }
};

Resultat topDown(const vector<Objet>& obj, ll W) {
    int n = (int)obj.size();
    TopDownRecursif td;
    td.obj = &obj;
    td.cols = (size_t)W + 1;
    td.memo.assign((size_t)(n + 1) * td.cols, -1);
    Resultat r;
    r.valeur = td.resoudre(n, W);
    releverMemoire();
    ll c = W;
    for (int i = n; i >= 1; i--) {
        if (td.resoudre(i, c) != td.resoudre(i - 1, c)) {
            r.choisis.push_back(i - 1);
            c -= obj[i - 1].poids;
        }
    }
    return r;
}

bool verifier(const vector<Objet>& obj, ll W, const Resultat& r, ll& poidsTot, ll& profitTot) {
    poidsTot = 0;
    profitTot = 0;
    vector<bool> vu(obj.size(), false);
    for (size_t k = 0; k < r.choisis.size(); k++) {
        int p = r.choisis[k];
        if (p < 0 || p >= (int)obj.size() || vu[p]) return false;
        vu[p] = true;
        poidsTot += obj[p].poids;
        profitTot += obj[p].profit;
    }
    return poidsTot <= W && profitTot == r.valeur;
}

string listeObjets(const vector<Objet>& obj, const Resultat& r) {
    if (r.choisis.empty()) return "none";
    vector<ll> ids;
    for (size_t k = 0; k < r.choisis.size(); k++) ids.push_back(obj[r.choisis[k]].idx);
    sort(ids.begin(), ids.end());
    string s;
    for (size_t k = 0; k < ids.size(); k++) {
        if (k) s += ";";
        s += to_string(ids[k]);
    }
    return s;
}

typedef Resultat (*Algo)(const vector<Objet>&, ll);

struct UneExecution { string statut, raison; double ms = 0.0, memMo = 0.0, extraMo = 0.0; };
struct Mesure {
    vector<UneExecution> runs;
    string statut;
    string raison;
    double msMoyen = 0.0;
    double memPicMo = 0.0;
    double extraMemMo = 0.0;
    Resultat res;
};

Mesure mesurer(Algo f, const Instance& ins, int reps) {
    Mesure m;
    m.statut = "OK";

    double total = 0.0, totalExtra = 0.0;
    int reussies = 0;
    for (int k = 0; k < reps; k++) {
        UneExecution e{"OK", "", 0.0, 0.0, 0.0};
        double avantMo = memoirePicProcessusMo();
        g_picMo = avantMo;
        auto t0 = chrono::steady_clock::now();
        g_limite = t0 + chrono::microseconds((long long)(TIMEOUT_SEC * 1e6));
        try {
            m.res = f(ins.objets, ins.W);
            auto t1 = chrono::steady_clock::now();
            e.ms = chrono::duration<double, milli>(t1 - t0).count();
            if (e.ms > TIMEOUT_SEC * 1000.0) {
                e.statut = "TIMEOUT";
                e.raison = "duree superieure a TIMEOUT_SEC";
            }
        } catch (const DepassementTemps& ex) {
            e.statut = "TIMEOUT";
            e.raison = ex.raison;
        } catch (const bad_alloc&) {
            e.statut = "MEMORY_LIMIT";
            e.raison = "bad_alloc";
        } catch (const length_error&) {
            e.statut = "MEMORY_LIMIT";
            e.raison = "length_error";
        } catch (const exception& ex) {
            e.statut = "ERROR";
            e.raison = ex.what();
        }
        releverMemoire();
        e.memMo = g_picMo;
        e.extraMo = max(0.0, e.memMo - avantMo);
        if (e.statut == "OK" && e.memMo > LIMITE_MEMOIRE_MO) {
            e.statut = "MEMORY_LIMIT";
            e.raison = "memoire pic superieure a LIMITE_MEMOIRE_MO";
        }
        m.runs.push_back(e);
        if (e.statut != "OK") {
            m.statut = e.statut;
            m.raison = e.raison;
            break;
        }
        total += e.ms;
        totalExtra += e.extraMo;
        reussies++;
        if (e.memMo > m.memPicMo) m.memPicMo = e.memMo;
        if (k == 0 && e.ms > SEUIL_REPETITION_MS) break;
    }

    if (m.statut == "OK" && reussies > 0) {
        m.msMoyen = total / reussies;
        m.extraMemMo = totalExtra / reussies;
    }
    return m;
}

struct Cumul {
    int n = 0;
    string famille, algo;
    int total = 0, ok = 0, timeout = 0, memlimit = 0, invalid = 0, erreur = 0;
    double sommeTemps = 0.0, sommeMem = 0.0, sommeExtra = 0.0;
};
map<string, Cumul> g_resume;

void cumuler(int n, const string& famille, const string& algo, const string& statut,
             double ms, double mem, double extra) {
    char cle[32];
    snprintf(cle, sizeof(cle), "%06d|", n);
    string k = string(cle) + famille + "|" + algo;
    auto it = g_resume.find(k);
    if (it == g_resume.end()) {
        Cumul c{n, famille, algo, 0, 0, 0, 0, 0, 0, 0.0, 0.0, 0.0};
        it = g_resume.insert(make_pair(k, c)).first;
    }
    Cumul& c = it->second;
    c.total++;
    if (statut == "OK") {
        c.ok++;
        c.sommeTemps += ms;
        c.sommeMem += mem;
        c.sommeExtra += extra;
    } else if (statut == "TIMEOUT") c.timeout++;
    else if (statut == "MEMORY_LIMIT") c.memlimit++;
    else if (statut == "INVALID_SOLUTION") c.invalid++;
    else c.erreur++;
}

string infoCompilateur() {
#ifdef __VERSION__
    string v = __VERSION__;
#else
    string v = "inconnu";
#endif
    for (size_t i = 0; i < v.size(); i++) {
        if (v[i] == '"' || v[i] == ',') v[i] = ' ';
    }
    return v;
}

void ecrireResume(const string& cheminResume) {
    ofstream s(cheminResume.c_str());
    s << "n,family,algorithm,instances,ok,timeout,memory_limit,invalid_solution,error,"
         "success_rate_pct,avg_time_ms,avg_measured_peak_memory_mb,avg_extra_memory_mb,compiler\n";
    string comp = infoCompilateur();
    for (const auto& kv : g_resume) {
        const Cumul& c = kv.second;
        s << c.n << "," << csvEscape(c.famille) << "," << c.algo << "," << c.total << "," << c.ok << ","
          << c.timeout << "," << c.memlimit << "," << c.invalid << "," << c.erreur << ","
          << (c.total ? (100.0 * c.ok / c.total) : 0.0) << ",";
        if (c.ok > 0) s << (c.sommeTemps / c.ok) << "," << (c.sommeMem / c.ok) << "," << (c.sommeExtra / c.ok);
        else s << ",,";
        s << ",\"" << comp << "\"\n";
    }
}

int main(int argc, char** argv) {
    string dossier;
    string prefixArg = "";

    if (argc > 1) dossier = argv[1];
    else {
        cout << "Chemin du dossier racine contenant les datasets :\n> ";
        getline(cin, dossier);
    }
    if (argc > 2) prefixArg = argv[2];

    dossier = nettoyerChemin(dossier);
    char sep = (dossier.find('\\') != string::npos && dossier.find('/') == string::npos) ? '\\' : '/';
    string base = dossier.empty() ? string(".") : dossier;
    string outDir = construireDossierSortie(base, prefixArg, sep);
    creerDossiersRecursif(outDir);

    cout << "Dossier racine  : " << base << "\n";
    cout << "Dossier sortie  : " << outDir << "\n";
    cout << "Limite temps : " << TIMEOUT_SEC << " s | Limite memoire : " << LIMITE_MEMOIRE_MO << " Mo | aucune coupure sur n\n";
    auto debutGlobal = chrono::steady_clock::now();

    vector<string> dirsToLoad;
    collecterDossiersRecursif(base, sep, dirsToLoad);
    sort(dirsToLoad.begin(), dirsToLoad.end());
    dirsToLoad.erase(unique(dirsToLoad.begin(), dirsToLoad.end()), dirsToLoad.end());

    vector<Instance> insts;
    for (const auto& d : dirsToLoad) chargerDossier(d, insts);
    if (insts.empty()) {
        cerr << "Aucune instance chargee dans : " << base << "\n";
        return 1;
    }

    stable_sort(insts.begin(), insts.end(), [](const Instance& a, const Instance& b) {
        return a.n < b.n;
    });

    string cheminOut  = joindreChemin(outDir, "results_dp.csv", sep);
    string cheminBrut = joindreChemin(outDir, "results_dp_raw.csv", sep);
    string cheminSum  = joindreChemin(outDir, "summary_dp.csv", sep);

    ofstream out(cheminOut.c_str());
    ofstream brut(cheminBrut.c_str());
    if (!out || !brut) {
        cerr << "Impossible de creer les fichiers de sortie dans : " << outDir << "\n";
        return 1;
    }

    out << "n,instance_id,family,capacity,algorithm,status,reason,time_avg_ms,runs_done,optimal_value,"
           "selected_count,selected_items,total_weight,total_profit,estimated_memory_mb,"
           "measured_peak_memory_mb,extra_memory_mb,compiler\n";
    brut << "n,instance_id,family,capacity,algorithm,run_id,status,reason,execution_time_ms,measured_peak_memory_mb,extra_memory_mb\n";
    string comp = infoCompilateur();

    map<int, array<int, 2>> okParN, toParN, memParN, invParN, errParN;
    map<int, int> sacsParN, diffParN;

    int currentAnnouncedN = -999999;

    for (size_t k = 0; k < insts.size(); k++) {
        Instance& I = insts[k];
        int n = I.n;

        if (n != currentAnnouncedN) {
            currentAnnouncedN = n;
            cout << "En cours : n=" << n << "\n";
        }

        sacsParN[n]++;
        double memMo = (double)(I.objets.size() + 1) * (double)(I.W + 1) * 8.0 / (1024.0 * 1024.0);
        const char* noms[2] = {"bottom_up", "top_down"};
        Algo algos[2] = {bottomUp, topDown};
        ll valeurs[2] = {-1, -1};
        int reps = (n > SEUIL_N) ? REPETITIONS_GRANDS : REPETITIONS_PETITS;

        for (int a = 0; a < 2; a++) {
            string statut = "OK";
            string raison = "";
            Mesure m;
            ll pt = 0, pp = 0;

            bool sauter = false;
            if (!ESSAYER_QUAND_MEME && memMo > LIMITE_MEMOIRE_MO) sauter = true;
            if (sizeof(void*) == 4 && memMo > 1500.0) sauter = true;

            if (sauter) {
                statut = "MEMORY_LIMIT";
                raison = "memoire estimee superieure a LIMITE_MEMOIRE_MO";
                m.runs.push_back({statut, raison, 0.0, 0.0, 0.0});
            } else {
                m = mesurer(algos[a], I, reps);
                statut = m.statut;
                raison = m.raison;
                if (statut == "OK" && !verifier(I.objets, I.W, m.res, pt, pp)) {
                    statut = "INVALID_SOLUTION";
                    raison = "solution DP invalide";
                }
            }

            if (statut == "TIMEOUT" || statut == "MEMORY_LIMIT") {
                cout << "  " << statut << " (" << raison << ") : " << I.id << " " << noms[a] << "\n";
            }

            for (size_t r = 0; r < m.runs.size(); r++) {
                brut << n << "," << csvEscape(I.id) << "," << csvEscape(I.famille) << "," << I.W << ","
                     << noms[a] << "," << (r + 1) << "," << m.runs[r].statut << "," << csvEscape(m.runs[r].raison) << ",";
                if (m.runs[r].statut == "OK") {
                    brut << m.runs[r].ms << "," << m.runs[r].memMo << "," << m.runs[r].extraMo << "\n";
                } else {
                    brut << ",,\n";
                }
            }

            out << n << "," << csvEscape(I.id) << "," << csvEscape(I.famille) << "," << I.W << ","
                << noms[a] << "," << statut << "," << csvEscape(raison) << ",";
            if (statut == "OK") {
                out << m.msMoyen << "," << m.runs.size() << "," << m.res.valeur << ","
                    << m.res.choisis.size() << "," << listeObjets(I.objets, m.res) << ","
                    << pt << "," << pp << ",";
                valeurs[a] = m.res.valeur;
            } else {
                out << ",,,,,,,";
            }
            out << memMo << ",";
            if (statut == "OK") out << m.memPicMo << "," << m.extraMemMo;
            else out << ",";
            out << ",\"" << comp << "\"\n";

            cumuler(n, I.famille, noms[a], statut, m.msMoyen, m.memPicMo, m.extraMemMo);
            if (statut == "OK") okParN[n][a]++;
            else if (statut == "TIMEOUT") toParN[n][a]++;
            else if (statut == "MEMORY_LIMIT") memParN[n][a]++;
            else if (statut == "INVALID_SOLUTION") invParN[n][a]++;
            else errParN[n][a]++;
        }

        if (valeurs[0] != -1 && valeurs[1] != -1 && valeurs[0] != valeurs[1]) {
            diffParN[n]++;
            cout << "ATTENTION valeurs differentes pour " << I.id << "\n";
        }
        out.flush();
        brut.flush();
    }

    ecrireResume(cheminSum);
    for (const auto& kv : sacsParN) {
        int n = kv.first;
        int reps = (n > SEUIL_N) ? REPETITIONS_GRANDS : REPETITIONS_PETITS;
        cout << "n=" << n << " (" << kv.second << " sacs, repetitions par execution : " << reps << ")\n";
        for (int a = 0; a < 2; a++) {
            cout << "    " << (a == 0 ? "bottom_up" : "top_down ") << " : " << okParN[n][a] << " OK, "
                 << toParN[n][a] << " TIMEOUT, " << memParN[n][a] << " MEMORY_LIMIT, "
                 << invParN[n][a] << " INVALID_SOLUTION, " << errParN[n][a] << " ERROR\n";
        }
        cout << "    valeurs differentes entre les deux methodes : " << diffParN[n] << "\n";
    }

    double ecoule = chrono::duration<double>(chrono::steady_clock::now() - debutGlobal).count();
    cout << "Duree totale : " << ecoule << " s\n";
    cout << "Termine. Resultats dans " << outDir << " : results_dp.csv, results_dp_raw.csv, summary_dp.csv\n";
    return 0;
}