// knapsack_frac.cpp
// Projet Knapsack - Partie II : sac a dos fractionnaire (glouton), 3 strategies
// Lit tous les dossiers (racine + sous-dossiers), affiche n en console,
// et traite toutes les tailles sans arret anticipe sur n.
// Enregistre les resultats dans : <prefix>\PR_KNAP\Code+Dataset+Results\Results\DP_FRAC

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iomanip>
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
typedef unsigned long long ull;

// ======================= REGLAGES (faciles a changer) =======================
const double TEMPS_TOTAL_SEC    = 86400.0; // limite globale large pour ne pas couper n=10000
const double TIMEOUT_SEC        = 60.0;    // temps maximum pour une mesure, sinon statut TIMEOUT
const double LIMITE_MEMOIRE_MO  = 1024.0;  // limite memoire (Mo), sinon statut MEMORY_LIMIT
const int    REPETITIONS_PETITS = 10;      // mesures par sac et par strategie si n <= SEUIL_N
const int    REPETITIONS_GRANDS = 3;       // mesures par sac et par strategie si n > SEUIL_N
const int    SEUIL_N            = 400;     // seuil entre petits et grands n (repetitions uniquement)
const int    APPELS_PETITS      = 100;     // appels chronometres ensemble si n <= SEUIL_N (puis divises)
const int    APPELS_GRANDS      = 1;       // appels par mesure si n > SEUIL_N
const int    PAR_FAMILLE        = 1000;    // sacs testes par famille et par taille (1000 = TOUS les sacs)
const double EPS                = 1e-9;    // tolerance pour comparer des valeurs reelles
const char*  FICHIER_CSV        = "results_fractional.csv";
const char*  FICHIER_TXT        = "results_fractional.txt";
const char*  FICHIER_RESUME     = "summary_fractional.csv";

// Chemin de sortie constant apres le prefixe utilisateur
const char*  RESULTS_RELATIVE   = "PR_KNAP\\Code+Dataset+Results\\Results";
const char*  ALGO_SUBDIR        = "DP_FRAC";
// ============================================================================

enum Strategie { VALEUR = 0, POIDS = 1, RATIO = 2 };
const int NB_STRAT = 3;
const char* NOMS_STRAT[NB_STRAT] = {"valeur_max", "poids_min", "ratio_max"};

struct Objet    { ll idx, poids, profit; };
struct Instance { string id, famille; int n = 0; ll W; vector<Objet> objets; };

struct Morceau  { ll idx, poids, profit; double fraction; };
struct Resultat {
    double valeur;
    double poidsTot;
    vector<Morceau> morceaux;
    ull ops;
    ull octets;
};

ull g_ops = 0;

struct DepassementTemps {
    string raison;
    explicit DepassementTemps(string r = "limite de temps depassee") : raison(move(r)) {}
};

struct DepassementMemoire {
    string raison;
    explicit DepassementMemoire(string r = "limite memoire depassee") : raison(move(r)) {}
};

chrono::steady_clock::time_point g_debut;
chrono::steady_clock::time_point g_finGlobal;
chrono::steady_clock::time_point g_limite;
unsigned long long g_compteurTemps = 0;

bool budgetEpuise() {
    return chrono::steady_clock::now() > g_finGlobal;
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

void verifierTemps() {
    if ((++g_compteurTemps & 4095ULL) == 0) {
        auto maintenant = chrono::steady_clock::now();
        if (maintenant > g_finGlobal)
            throw DepassementTemps("budget global de temps epuise");
        if (maintenant > g_limite)
            throw DepassementTemps("limite TIMEOUT_SEC depassee pendant l'execution");
        if (memoirePicProcessusMo() > LIMITE_MEMOIRE_MO)
            throw DepassementMemoire("memoire pic superieure a LIMITE_MEMOIRE_MO");
    }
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
    char sep = ',';
    if (ligne.find(',') == string::npos && ligne.find(';') != string::npos) sep = ';';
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

void collecterDossiersDataset(const string& root, vector<string>& dirs) {
    dirs.clear();
    char sep = (root.find('\\') != string::npos && root.find('/') == string::npos) ? '\\' : '/';
    string base = root.empty() ? string(".") : root;

    string dummyInst, dummyObj;
    if (trouverFichiersDansDossier(base, dummyInst, dummyObj)) {
        dirs.push_back(base);
    }

#ifdef _WIN32
    WIN32_FIND_DATAA fd;
    HANDLE h = FindFirstFileA((base + "\\*").c_str(), &fd);
    if (h != INVALID_HANDLE_VALUE) {
        do {
            if (!(fd.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY)) continue;
            string nom = fd.cFileName;
            if (nom == "." || nom == "..") continue;
            string sub = base + sep + nom;
            if (trouverFichiersDansDossier(sub, dummyInst, dummyObj)) {
                dirs.push_back(sub);
            }
        } while (FindNextFileA(h, &fd));
        FindClose(h);
    }
#else
    DIR* dir = opendir(base.c_str());
    if (dir) {
        struct dirent* ent;
        while ((ent = readdir(dir)) != nullptr) {
            string nom = ent->d_name;
            if (nom == "." || nom == "..") continue;
            string sub = base + sep + nom;
            if (trouverFichiersDansDossier(sub, dummyInst, dummyObj)) {
                dirs.push_back(sub);
            }
        }
        closedir(dir);
    }
#endif
    sort(dirs.begin(), dirs.end());
    dirs.erase(unique(dirs.begin(), dirs.end()), dirs.end());
}

bool chargerDossier(const string& dossier, vector<Instance>& out) {
    string cheminInst, cheminObj;
    if (!trouverFichiersDansDossier(dossier, cheminInst, cheminObj)) {
        cout << "  fichiers instances*.csv / items*.csv introuvables dans : " << dossier << "\n";
        return false;
    }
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
    if (cId < 0 || cFam < 0 || cCap < 0) {
        cout << "  colonnes non reconnues dans instances : " << ligne << "\n";
        return false;
    }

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
    if (oId < 0 || oIdx < 0 || oW < 0 || oP < 0) {
        cout << "  colonnes non reconnues dans items : " << ligne << "\n";
        return false;
    }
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

struct Produit128 { ull haut, bas; };

Produit128 multiplier(ull a, ull b) {
    const ull MASQUE = 0xFFFFFFFFULL;
    ull a0 = a & MASQUE, a1 = a >> 32;
    ull b0 = b & MASQUE, b1 = b >> 32;
    ull p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    ull milieu = (p00 >> 32) + (p01 & MASQUE) + (p10 & MASQUE);
    Produit128 r;
    r.bas = (milieu << 32) | (p00 & MASQUE);
    r.haut = p11 + (p01 >> 32) + (p10 >> 32) + (milieu >> 32);
    return r;
}

int comparerProduits(const Produit128& a, const Produit128& b) {
    if (a.haut != b.haut) return a.haut < b.haut ? -1 : 1;
    if (a.bas != b.bas) return a.bas < b.bas ? -1 : 1;
    return 0;
}

struct Comparateur {
    const vector<Objet>* obj;
    int strat;
    bool operator()(size_t a, size_t b) const {
        g_ops++;
        verifierTemps();
        const Objet& x = (*obj)[a];
        const Objet& y = (*obj)[b];
        if (strat == VALEUR) {
            if (x.profit != y.profit) return x.profit > y.profit;
        } else if (strat == POIDS) {
            if (x.poids != y.poids) return x.poids < y.poids;
        } else {
            bool xInf = (x.poids == 0), yInf = (y.poids == 0);
            if (xInf != yInf) return xInf;
            if (!xInf) {
                int c = comparerProduits(multiplier((ull)x.profit, (ull)y.poids),
                                         multiplier((ull)y.profit, (ull)x.poids));
                if (c != 0) return c > 0;
            }
        }
        return x.idx < y.idx;
    }
};

Resultat glouton(const vector<Objet>& obj, ll W, int strat) {
    g_ops = 0;
    vector<size_t> ordre(obj.size());
    for (size_t i = 0; i < ordre.size(); i++) ordre[i] = i;
    g_ops += ordre.size();

    Comparateur cmp;
    cmp.obj = &obj;
    cmp.strat = strat;
    sort(ordre.begin(), ordre.end(), cmp);

    Resultat r;
    r.valeur = 0;
    r.poidsTot = 0;
    ll restant = W;
    for (size_t k = 0; k < ordre.size(); k++) {
        g_ops++;
        verifierTemps();
        const Objet& x = obj[ordre[k]];
        if (x.poids <= restant) {
            Morceau m; m.idx = x.idx; m.poids = x.poids; m.profit = x.profit; m.fraction = 1.0;
            r.morceaux.push_back(m);
            restant -= x.poids;
            r.valeur += (double)x.profit;
            r.poidsTot += (double)x.poids;
        } else {
            double f = (double)restant / (double)x.poids;
            if (f > 0) {
                Morceau m; m.idx = x.idx; m.poids = x.poids; m.profit = x.profit; m.fraction = f;
                r.morceaux.push_back(m);
                r.valeur += f * (double)x.profit;
                r.poidsTot += (double)restant;
            }
            break;
        }
    }
    r.ops = g_ops;
    r.octets = (ull)(ordre.capacity() * sizeof(size_t) + r.morceaux.capacity() * sizeof(Morceau));
    return r;
}

bool verifier(ll W, const Resultat& r) {
    double w = 0, v = 0;
    for (size_t k = 0; k < r.morceaux.size(); k++) {
        const Morceau& m = r.morceaux[k];
        if (m.fraction <= 0 || m.fraction > 1 + EPS) return false;
        w += m.fraction * (double)m.poids;
        v += m.fraction * (double)m.profit;
    }
    bool poidsOk = w <= (double)W + EPS;
    bool valeurOk = fabs(v - r.valeur) <= EPS * max(1.0, fabs(v));
    return poidsOk && valeurOk;
}

string listeFractions(const Resultat& r) {
    vector<Morceau> v = r.morceaux;
    sort(v.begin(), v.end(), [](const Morceau& a, const Morceau& b) { return a.idx < b.idx; });
    ostringstream s;
    s << fixed << setprecision(4);
    for (size_t k = 0; k < v.size(); k++) {
        if (k) s << ";";
        s << v[k].idx << ":" << v[k].fraction;
    }
    return v.empty() ? string("none") : s.str();
}

struct Mesure {
    string statut;
    string raison;
    double msMoyen;
    double memPicMo;
    string tempsRuns;
    int nbRuns;
    Resultat res;
};

Mesure mesurer(const vector<Objet>& obj, ll W, int strat, int reps, int appels) {
    Mesure m;
    m.statut = "OK"; m.raison = ""; m.msMoyen = 0; m.memPicMo = 0; m.nbRuns = 0;
    m.res.valeur = 0; m.res.poidsTot = 0; m.res.ops = 0; m.res.octets = 0;
    ostringstream runs;
    runs << fixed << setprecision(6);
    double total = 0;
    for (int k = 0; k < reps; k++) {
        if (budgetEpuise()) {
            m.statut = "TIMEOUT";
            m.raison = "budget global de temps epuise";
            break;
        }
        chrono::steady_clock::time_point t0 = chrono::steady_clock::now();
        chrono::steady_clock::time_point fin = t0 + chrono::microseconds((long long)(TIMEOUT_SEC * 1e6));
        g_limite = (fin < g_finGlobal) ? fin : g_finGlobal;
        try {
            for (int a = 0; a < appels; a++) m.res = glouton(obj, W, strat);
        } catch (const DepassementTemps& ex) {
            m.statut = "TIMEOUT";
            m.raison = ex.raison;
            break;
        } catch (const DepassementMemoire& ex) {
            m.statut = "MEMORY_LIMIT";
            m.raison = ex.raison;
            break;
        } catch (const bad_alloc&) {
            m.statut = "MEMORY_LIMIT";
            m.raison = "bad_alloc";
            break;
        } catch (const length_error&) {
            m.statut = "MEMORY_LIMIT";
            m.raison = "length_error";
            break;
        }
        chrono::steady_clock::time_point t1 = chrono::steady_clock::now();
        double ms = chrono::duration<double, milli>(t1 - t0).count() / appels;
        if (ms * appels > TIMEOUT_SEC * 1000.0) {
            m.statut = "TIMEOUT";
            m.raison = "duree d'execution superieure a TIMEOUT_SEC";
            break;
        }
        double curMemMo = memoirePicProcessusMo();
        if (curMemMo > m.memPicMo) m.memPicMo = curMemMo;
        if (curMemMo > LIMITE_MEMOIRE_MO) {
            m.statut = "MEMORY_LIMIT";
            m.raison = "memoire pic superieure a LIMITE_MEMOIRE_MO";
            break;
        }
        if (k) runs << ";";
        runs << ms;
        total += ms;
        m.nbRuns++;
    }
    if (m.statut == "OK" && m.nbRuns > 0) m.msMoyen = total / m.nbRuns;
    m.tempsRuns = runs.str();
    return m;
}

struct Resume {
    int n, strat, total, ok, timeout, memlimit, invalid, optimal;
    double sommeTemps, sommeEcart;
    double sommeOps, sommeOctets, sommeMemPic;
};

void ecrireResume(const string& cheminResume, const map<pair<int, int>, Resume>& g_resume) {
    ofstream s(cheminResume.c_str());
    s << "n,strategy,instances,ok,timeout,memory_limit,invalid_solution,optimal_count,optimal_rate_pct,"
         "avg_time_ms,avg_ops,avg_memory_bytes,avg_peak_memory_mb,avg_gap_to_best\n";
    s << fixed << setprecision(6);
    for (const auto& kv : g_resume) {
        const Resume& r = kv.second;
        s << r.n << "," << NOMS_STRAT[r.strat] << "," << r.total << "," << r.ok << ","
          << r.timeout << "," << r.memlimit << "," << r.invalid << "," << r.optimal << ","
          << (r.total ? 100.0 * r.optimal / r.total : 0) << ",";
        if (r.ok > 0)
            s << (r.sommeTemps / r.ok) << "," << (r.sommeOps / r.ok) << ","
              << (r.sommeOctets / r.ok) << "," << (r.sommeMemPic / r.ok) << ","
              << (r.sommeEcart / r.ok);
        else s << ",,,,";
        s << "\n";
    }
}

int main(int argc, char** argv) {
    string dossier;
    string prefixArg = "";

    if (argc > 1) dossier = argv[1];
    else {
        cout << "Chemin du dossier contenant instances*.csv et items*.csv :\n> ";
        getline(cin, dossier);
    }
    if (argc > 2) prefixArg = argv[2];

    dossier = nettoyerChemin(dossier);
    char sep = (dossier.find('\\') != string::npos && dossier.find('/') == string::npos) ? '\\' : '/';
    string outDir = construireDossierSortie(dossier, prefixArg, sep);
    creerDossiersRecursif(outDir);

    cout << "Dossier dataset : " << dossier << "\n";
    cout << "Dossier sortie  : " << outDir << "\n";
    cout << "Limite temps : " << TIMEOUT_SEC << " s | Limite memoire : " << LIMITE_MEMOIRE_MO << " Mo | aucune coupure sur n\n";

    g_debut = chrono::steady_clock::now();
    g_finGlobal = g_debut + chrono::microseconds((long long)(TEMPS_TOTAL_SEC * 1e6));

    vector<string> dirsToLoad;
    collecterDossiersDataset(dossier, dirsToLoad);
    vector<Instance> insts;
    for (const auto& d : dirsToLoad) {
        chargerDossier(d, insts);
    }
    if (insts.empty()) {
        cerr << "Impossible de charger les fichiers dans : " << dossier << "\n";
        return 1;
    }

    string cheminCsv = joindreChemin(outDir, FICHIER_CSV, sep);
    string cheminTxt = joindreChemin(outDir, FICHIER_TXT, sep);
    string cheminSum = joindreChemin(outDir, FICHIER_RESUME, sep);

    ofstream csv(cheminCsv.c_str());
    ofstream txt(cheminTxt.c_str());
    if (!csv || !txt) {
        cerr << "Impossible de creer les fichiers de sortie dans : " << outDir << "\n";
        return 1;
    }

    csv << "n,instance_id,family,capacity,strategy,status,reason,time_avg_ms,runs_done,run_times_ms,"
           "ops,memory_bytes,peak_memory_mb,total_value,total_weight,items_full,items_partial,"
           "selected_items_fractions,gap_to_best,is_optimal,verified\n";
    csv << fixed << setprecision(6);
    txt << "RESULTATS - SAC A DOS FRACTIONNAIRE (glouton)\n"
        << "ecart = meilleure valeur - valeur de la strategie | ops = operations | memoire = octets alloues\n";

    int currentAnnouncedN = -999999;
    map<pair<int, int>, Resume> resume;
    map<int, int> traitesParN, memesParN;
    map<int, array<int, NB_STRAT>> okParN, toParN, memParN, invParN, optParN;

    for (size_t k = 0; k < insts.size(); k++) {
        Instance& I = insts[k];
        int n = I.n;

        if (n != currentAnnouncedN) {
            currentAnnouncedN = n;
            cout << "En cours : n=" << n << "\n";
        }

        int reps   = (n > SEUIL_N) ? REPETITIONS_GRANDS : REPETITIONS_PETITS;
        int appels = (n > SEUIL_N) ? APPELS_GRANDS      : APPELS_PETITS;

        Mesure M[NB_STRAT];
        for (int s = 0; s < NB_STRAT; s++) {
            M[s] = mesurer(I.objets, I.W, s, reps, appels);
            if (M[s].statut == "OK" && !verifier(I.W, M[s].res)) {
                M[s].statut = "INVALID_SOLUTION";
                M[s].raison = "contrainte de capacite ou valeur invalide";
            }
        }

        double best = -1;
        bool toutes = true;
        for (int s = 0; s < NB_STRAT; s++) {
            if (M[s].statut != "OK") { toutes = false; continue; }
            if (M[s].res.valeur > best) best = M[s].res.valeur;
        }
        if (toutes) {
            bool egales = true;
            for (int s = 0; s < NB_STRAT; s++)
                if (fabs(M[s].res.valeur - best) > EPS * max(1.0, fabs(best))) egales = false;
            if (egales) memesParN[n]++;
        }
        traitesParN[n]++;

        txt << "\nSac " << I.id << " | famille " << I.famille << " | n=" << n << " | W=" << I.W
            << " | objets=" << I.objets.size() << "\n";

        for (int s = 0; s < NB_STRAT; s++) {
            const Mesure& m = M[s];
            bool ok = (m.statut == "OK");
            double ecart = ok ? best - m.res.valeur : 0;
            bool optimal = ok && ecart <= EPS * max(1.0, fabs(best));
            int nbComplets = 0, nbPartiels = 0;
            if (ok)
                for (size_t q = 0; q < m.res.morceaux.size(); q++) {
                    if (m.res.morceaux[q].fraction >= 1 - EPS) nbComplets++;
                    else nbPartiels++;
                }

            csv << n << "," << csvEscape(I.id) << "," << csvEscape(I.famille) << "," << I.W << "," << NOMS_STRAT[s] << ","
                << m.statut << "," << csvEscape(m.raison);
            if (ok) {
                csv << "," << m.msMoyen << "," << m.nbRuns << "," << csvEscape(m.tempsRuns) << ","
                    << m.res.ops << "," << m.res.octets << "," << m.memPicMo << ","
                    << m.res.valeur << "," << m.res.poidsTot << "," << nbComplets << "," << nbPartiels << ","
                    << csvEscape(listeFractions(m.res)) << "," << ecart << "," << (optimal ? "oui" : "non") << ","
                    << "VERIFIED\n";
            } else {
                csv << ",,,,,,,,,,,,,,\n";
            }

            txt << "  " << NOMS_STRAT[s] << " : ";
            if (ok) {
                txt << fixed << setprecision(4)
                    << "valeur=" << m.res.valeur
                    << " | ecart=" << ecart << (optimal ? " (OPTIMALE)" : "")
                    << " | temps=" << setprecision(6) << m.msMoyen << setprecision(4) << " ms"
                    << " | ops=" << m.res.ops
                    << " | memoire=" << m.res.octets << " o"
                    << " | pic_proc=" << setprecision(2) << m.memPicMo << setprecision(4) << " Mo\n"
                    << "      objets (indice:fraction) : " << listeFractions(m.res) << "\n";
            } else {
                txt << m.statut << (m.raison.empty() ? "" : " (" + m.raison + ")") << "\n";
            }

            Resume& r = resume[{n, s}];
            r.n = n; r.strat = s; r.total++;
            if (ok) {
                r.ok++; r.sommeTemps += m.msMoyen; r.sommeEcart += ecart;
                r.sommeOps += (double)m.res.ops; r.sommeOctets += (double)m.res.octets;
                r.sommeMemPic += m.memPicMo;
                okParN[n][s]++;
            }
            if (m.statut == "TIMEOUT") { r.timeout++; toParN[n][s]++; }
            if (m.statut == "MEMORY_LIMIT") { r.memlimit++; memParN[n][s]++; }
            if (m.statut == "INVALID_SOLUTION") { r.invalid++; invParN[n][s]++; }
            if (optimal) { r.optimal++; optParN[n][s]++; }

            if (m.statut == "TIMEOUT" || m.statut == "MEMORY_LIMIT")
                cout << "  " << m.statut << " (" << m.raison << ") : " << I.id << " " << NOMS_STRAT[s] << "\n";
        }
        csv.flush();
        txt.flush();
    }

    ecrireResume(cheminSum, resume);

    for (const auto& kv : traitesParN) {
        int n = kv.first;
        int reps   = (n > SEUIL_N) ? REPETITIONS_GRANDS : REPETITIONS_PETITS;
        int appels = (n > SEUIL_N) ? APPELS_GRANDS      : APPELS_PETITS;
        cout << "n=" << n << " : " << kv.second << " sacs traites, "
             << reps << " repetitions de " << appels << " appel(s)\n";
        for (int s = 0; s < NB_STRAT; s++) {
            cout << "    " << NOMS_STRAT[s] << " : " << okParN[n][s] << " OK, "
                 << toParN[n][s] << " TIMEOUT, " << memParN[n][s] << " MEMORY_LIMIT, "
                 << optParN[n][s] << " optimales";
            if (invParN[n][s] > 0) cout << ", " << invParN[n][s] << " INVALID_SOLUTION";
            cout << "\n";
        }
        cout << "    les 3 strategies donnent la meme valeur : " << memesParN[n] << " / " << kv.second << " sacs\n";
    }

    double ecoule = chrono::duration<double>(chrono::steady_clock::now() - g_debut).count();
    txt << "\nFin des resultats.\n";
    cout << "Duree totale : " << ecoule << " s\n";
    cout << "Termine. Resultats dans " << outDir << " : " << FICHIER_CSV << ", " << FICHIER_TXT << ", " << FICHIER_RESUME << "\n";
    return 0;
}