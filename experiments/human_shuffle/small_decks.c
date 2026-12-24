/* Every script within a budget, for decks of at most 7 cards.  See small_decks.py.

   usage: small_decks N BUDGET EPS_NUM EPS_DEN CAP LOG2_TABLE SEED
   stdin: integer costs, 0 for "not available":
     riffle[s], s = 1..N;  cut[s][k];  stack[s][t];  move[s]   (rows of N, 1-based)

   Depth-first search over (piles, law of the deck).  Masses are exact integers over
   2^coins.  Two states with the same piles whose laws differ by a renaming of the cards
   have the same futures, so each is searched once, at its least cost; they are
   recognised by a 54-bit hash, which is the only step that is not exact.
   Riffles in a row on different piles commute and are taken from left to right. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned long long u64;
typedef unsigned __int128 mass;
enum { MAXN = 7, MAXM = 5040, MAXBITS = 100, MAXPATH = 128, SPLIT = 4 };

typedef struct { int count; u64 weight[1 << MAXN]; short *map[1 << MAXN]; } Riffle;
typedef struct {
    int piles, size[MAXN], cost, last, coins, done, steps;
    unsigned char path[MAXPATH][3];
} State;
typedef struct { State s; mass *law; } Job;
typedef struct { long nodes; int found; State best; mass off; int off_coins; } Result;

static int N, M, BUDGET, CAP, deck[MAXM][MAXN];
static int riffle_cost[MAXN + 1], cut_cost[MAXN + 1][MAXN + 1];
static int stack_cost[MAXN + 1][MAXN + 1], move_cost[MAXN + 1], min_riffle, min_stack;
static Riffle riffles[MAXN][MAXN + 1];
static short *moves[MAXN][MAXN][MAXN], *near_[3];
static mass limit[MAXBITS + 1];         /* TV <= eps iff the sum of |M mass - 2^coins| is <= this */
static u64 *table, mask, seed;
static Job *jobs;
static int njobs;

static int rank_of(const int *d) {
    int r = 0;
    for (int i = 0; i < N; i++) {
        int c = 0;
        for (int j = i + 1; j < N; j++) c += d[j] < d[i];
        r = r * (N - i) + c;
    }
    return r;
}

static void unrank(int r, int *d) {
    int digit[MAXN], used[MAXN] = {0};
    for (int i = N - 1; i >= 0; i--) { digit[i] = r % (N - i); r /= N - i; }
    for (int i = 0; i < N; i++)
        for (int v = 0, k = digit[i]; v < N; v++)
            if (!used[v] && !k--) { d[i] = v; used[v] = 1; break; }
}

/* deck -> deck with the card of place q[i] at place i */
static short *rearrangement(const int *q) {
    short *map = malloc(M * sizeof *map);
    for (int a = 0; a < M; a++) {
        int e[MAXN];
        for (int i = 0; i < N; i++) e[i] = deck[a][q[i]];
        map[a] = rank_of(e);
    }
    return map;
}

static u64 mix(u64 h) {
    h = (h ^ h >> 32) * 0xd6e8feb86659fd93ULL;
    h = (h ^ h >> 32) * 0xd6e8feb86659fd93ULL;
    return h ^ h >> 32;
}

/* The sum runs over all decks of a mix of the masses at the deck and three rearrangements
   of it, so it does not depend on the names of the cards. */
static int seen(const State *s, const mass *law) {
    u64 e[MAXM], h = 0, key = 1;
    for (int a = 0; a < M; a++) {
        mass v = law[a] << (MAXBITS - s->coins);
        e[a] = mix(mix((u64)v + seed) * 3 + (u64)(v >> 64));
    }
    for (int a = 0; a < M; a++)
        h += mix(mix(mix(e[a] * 3 + e[near_[0][a]]) * 5 + e[near_[1][a]]) * 7 + e[near_[2][a]]);
    for (int i = 0; i < s->piles; i++) key = key * 8 + s->size[i];
    h = mix(h + mix(key * 16 + s->last + 1));
    u64 tag = h & ~1023ULL, entry = tag | s->cost;
    if (!tag) return 0;
    for (u64 i = h * 0x9e3779b97f4a7c15ULL >> 8 & mask, t = 0; t < 512; t++, i = (i + 1) & mask) {
        u64 old = __atomic_load_n(&table[i], __ATOMIC_RELAXED);
        if (!old && __atomic_compare_exchange_n(&table[i], &old, entry, 0,
                                                __ATOMIC_RELAXED, __ATOMIC_RELAXED)) return 0;
        while ((old & ~1023ULL) == tag) {
            if (old <= entry) return 1;
            if (__atomic_compare_exchange_n(&table[i], &old, entry, 0,
                                            __ATOMIC_RELAXED, __ATOMIC_RELAXED)) return 0;
        }
    }
    return 0;                           /* a full table costs time, not correctness */
}

static mass distance(const mass *law, int coins) {
    mass total = 0, one = (mass)1 << coins;
    for (int a = 0; a < M; a++) {
        mass v = law[a] * M;
        total += v > one ? v - one : one - v;
    }
    return total;
}

static State after(const State *s, int kind, int i, int k, int cost) {
    State t = *s;
    t.path[t.steps][0] = kind; t.path[t.steps][1] = i; t.path[t.steps++][2] = k;
    t.cost += cost;
    t.last = -1;
    return t;
}

static void go(const State *s, const mass *law, int depth, Result *res) {
    int left = BUDGET - s->cost - min_stack * (s->piles - 1);
    res->nodes++;
    if (left < 0 || (!s->done && left < min_riffle)) return;
    if (s->done && s->piles == 1) {
        if (!res->found || s->cost < res->best.cost) { res->found = 1; res->best = *s; }
        return;
    }
    if (depth == 0) {                   /* hand the rest to a worker */
        jobs = realloc(jobs, (njobs + 1) * sizeof *jobs);
        jobs[njobs].s = *s;
        jobs[njobs].law = malloc(M * sizeof *law);
        memcpy(jobs[njobs++].law, law, M * sizeof *law);
        return;
    }
    if (depth < 0 && seen(s, law)) return;
    if (s->steps >= MAXPATH) { fprintf(stderr, "path too long\n"); exit(2); }
    mass next[MAXM];
    for (int i = 0, at = 0; i < s->piles; at += s->size[i++]) {
        int z = s->size[i];
        if (!s->done && z >= 2 && z <= CAP && i >= s->last && left >= riffle_cost[z]) {
            const Riffle *f = &riffles[at][z];
            State t = after(s, 'r', i, 1, riffle_cost[z]);
            t.last = i;
            t.coins += z;
            if (t.coins > MAXBITS) { fprintf(stderr, "too many coins\n"); exit(2); }
            memset(next, 0, M * sizeof *next);
            for (int w = 0; w < f->count; w++)
                for (int a = 0; a < M; a++) next[f->map[w][a]] += f->weight[w] * law[a];
            mass off = distance(next, t.coins);
            t.done = off <= limit[t.coins];
            if (res->off_coins < 0 || off << (MAXBITS - t.coins) < res->off << (MAXBITS - res->off_coins)) {
                res->off = off; res->off_coins = t.coins;
            }
            go(&t, next, depth - 1, res);
        }
        for (int k = 1; k < z && !s->done; k++)
            if (cut_cost[z][k] && left >= cut_cost[z][k] + min_stack + min_riffle) {
                State t = after(s, 'c', i, k, cut_cost[z][k]);
                for (int j = t.piles++; j > i + 1; j--) t.size[j] = t.size[j - 1];
                t.size[i] = k;
                t.size[i + 1] = z - k;
                go(&t, law, depth - 1, res);
            }
        if (i + 1 < s->piles) {
            int y = s->size[i + 1];
            if (stack_cost[z][y]) {
                State t = after(s, 's', i, 0, stack_cost[z][y]);
                t.size[i] = z + y;
                for (int j = i + 1; j < t.piles - 1; j++) t.size[j] = t.size[j + 1];
                t.piles--;
                go(&t, law, depth - 1, res);
            }
            if (!s->done && move_cost[y] && left >= move_cost[y] + min_riffle) {
                State t = after(s, 'm', i, 0, move_cost[y]);
                t.size[i] = y;
                t.size[i + 1] = z;
                for (int a = 0; a < M; a++) next[moves[at][z][y][a]] = law[a];
                go(&t, next, depth - 1, res);
            }
        }
    }
}

static void read_costs(void) {
    int bad = 0;
    for (int s = 1; s <= N; s++) bad |= scanf("%d", &riffle_cost[s]) != 1;
    for (int s = 1; s <= N; s++) for (int k = 1; k <= N; k++) bad |= scanf("%d", &cut_cost[s][k]) != 1;
    for (int s = 1; s <= N; s++) for (int t = 1; t <= N; t++) bad |= scanf("%d", &stack_cost[s][t]) != 1;
    for (int s = 1; s <= N; s++) bad |= scanf("%d", &move_cost[s]) != 1;
    if (bad) { fprintf(stderr, "bad cost table\n"); exit(2); }
    min_riffle = min_stack = 1 << 20;
    for (int s = 2; s <= N; s++) if (s <= CAP && riffle_cost[s] < min_riffle) min_riffle = riffle_cost[s];
    for (int s = 1; s <= N; s++) for (int t = 1; s + t <= N; t++)
        if (stack_cost[s][t] && stack_cost[s][t] < min_stack) min_stack = stack_cost[s][t];
}

int main(int argc, char **argv) {
    if (argc != 8) return 2;
    N = atoi(argv[1]); BUDGET = atoi(argv[2]); CAP = atoi(argv[5]);
    u64 num = strtoull(argv[3], 0, 10), den = strtoull(argv[4], 0, 10);
    mask = (1ULL << atoi(argv[6])) - 1;
    seed = mix(0x9e3779b97f4a7c15ULL * (1 + strtoull(argv[7], 0, 10)));
    if (N < 2 || N > MAXN || BUDGET < 0 || BUDGET > 1023 || num >= 1ULL << 40 || den >= 1ULL << 60) return 2;
    M = 1;
    for (int i = 2; i <= N; i++) M *= i;
    for (int a = 0; a < M; a++) unrank(a, deck[a]);
    read_costs();
    mass whole = (mass)2 * M * num / den, part = (mass)2 * M * num % den;
    for (int b = 0; b <= MAXBITS; b++) {
        limit[b] = whole;
        part *= 2;
        whole = 2 * whole + part / den;
        part %= den;
    }
    int id[MAXN] = {0}, q[MAXN];
    for (int i = 0; i < N; i++) id[i] = i;
    for (int s = 2; s <= N; s++)
        for (int at = 0; at + s <= N; at++) {
            Riffle *f = &riffles[at][s];
            u64 same = 0;
            for (int w = 0; w < 1 << s; w++) {
                int top = 0, low = s - __builtin_popcount(w);
                memcpy(q, id, sizeof q);
                for (int i = 0; i < s; i++) q[at + i] = at + (w >> i & 1 ? low++ : top++);
                if (!memcmp(q, id, N * sizeof *q)) { same++; continue; }
                f->weight[f->count] = 1;
                f->map[f->count++] = rearrangement(q);
            }
            f->weight[f->count] = same;
            f->map[f->count++] = rearrangement(id);
        }
    for (int at = 0; at < N; at++)
        for (int a = 1; at + a < N; a++)
            for (int b = 1; at + a + b <= N; b++) {
                memcpy(q, id, sizeof q);
                for (int i = 0; i < b; i++) q[at + i] = at + a + i;
                for (int i = 0; i < a; i++) q[at + b + i] = at + i;
                moves[at][a][b] = rearrangement(q);
            }
    memcpy(q, id, sizeof q); q[0] = 1; q[1] = 0; near_[0] = rearrangement(q);
    memcpy(q, id, sizeof q); q[N - 2] = N - 1; q[N - 1] = N - 2; near_[1] = rearrangement(q);
    for (int i = 0; i < N; i++) q[i] = (i + 1) % N;
    near_[2] = rearrangement(q);
    table = calloc(mask + 1, sizeof *table);

    static mass law[MAXM];
    static State start;
    law[0] = 1;
    start.piles = 1; start.size[0] = N; start.last = -1;
    start.done = distance(law, 0) <= limit[0];
    Result all = {0};
    all.off = distance(law, 0);
    go(&start, law, SPLIT, &all);
    #pragma omp parallel for schedule(dynamic, 1)
    for (int j = 0; j < njobs; j++) {
        Result r = {0};
        r.off_coins = -1;
        go(&jobs[j].s, jobs[j].law, -1, &r);
        #pragma omp critical
        {
            all.nodes += r.nodes;
            if (r.found && (!all.found || r.best.cost < all.best.cost)) { all.found = 1; all.best = r.best; }
            if (r.off_coins >= 0 && r.off << (MAXBITS - r.off_coins) < all.off << (MAXBITS - all.off_coins)) {
                all.off = r.off; all.off_coins = r.off_coins;
            }
        }
    }
    printf("nodes %ld\n", all.nodes);
    printf("least %llu %llu %d\n", (u64)(all.off >> 64), (u64)all.off, all.off_coins);
    printf("cost %d\n", all.found ? all.best.cost : -1);
    for (int i = 0; all.found && i < all.best.steps; i++)
        printf("%c %d %d\n", all.best.path[i][0], all.best.path[i][1], all.best.path[i][2]);
    return 0;
}
