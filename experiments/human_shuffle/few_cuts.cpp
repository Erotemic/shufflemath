// Usage: few_cuts n cap cuts.  Runs through all scripts with this many cuts, up to the last stack, and prints
// those that a simple count does not rule out.  See few_cuts.py.
//
// A block is a set of cards that a cut separated before they were riffled.  Every pile that can
// be riffled is riffled at once, which only widens what is possible.  A pile is a list of
// segments with the blocks that may occur in each.  If e places miss b cards for sure then
// TV >= max(e, b) / n, so a script is dropped when some segment has max(e, b) >= 2.
//
// Output: per script its actions "0 pile k" (cut; the rest becomes the last pile) and
// "1 i j" (pile j under pile i; the last pile takes slot j).
#include <cstdio>
#include <cstdlib>
#include <vector>
using std::vector;

struct Segment { int size, blocks; bool mixed; };
struct Pile {
    int k = 0, size = 0;
    Segment s[8];
    void push(Segment g) { s[k++] = g; size += g.size; }
};
struct State {
    int piles = 0, blocks = 0, ops = 0;
    int block[8];
    Pile p[7];
    short op[14][3];
    void log(int a, int b, int c) { op[ops][0] = a; op[ops][1] = b; op[ops++][2] = c; }
};
static int n, cap;

static void riffle(Pile &p) {
    if (p.size > cap) return;
    int all = 0;
    for (int i = 0; i < p.k; i++) all |= p.s[i].blocks;
    p.k = 1;
    p.s[0] = {p.size, all, true};
}

static State cut(const State &s, int i, int k) {
    State t = s;
    Pile top, rest;
    int left = k;
    for (int j = 0; j < s.p[i].k; j++) {
        Segment g = s.p[i].s[j];
        if (left >= g.size) { top.push(g); left -= g.size; }
        else if (!left) rest.push(g);
        else {
            Segment a = g, b = g;
            a.size = left;
            b.size = g.size - left;
            if (!g.mixed) {                 // a single block in its old order: two blocks now
                t.block[__builtin_ctz(g.blocks)] = a.size;
                b.blocks = 1 << t.blocks;
                t.block[t.blocks++] = b.size;
            }
            top.push(a);
            rest.push(b);
            left = 0;
        }
    }
    riffle(top);
    riffle(rest);
    t.p[i] = top;
    t.p[t.piles++] = rest;
    t.log(0, i, k);
    return t;
}

static State stack(const State &s, int i, int j) {
    State t = s;
    for (int q = 0; q < s.p[j].k; q++) t.p[i].push(s.p[j].s[q]);
    riffle(t.p[i]);
    t.p[j] = t.p[--t.piles];
    t.log(1, i, j);
    return t;
}

static bool hard(const State &s) {
    for (int i = 0; i < 2; i++)
        for (int j = 0; j < s.p[i].k; j++) {
            int missing = 0;
            for (int b = 0; b < s.blocks; b++)
                if (!(s.p[i].s[j].blocks >> b & 1)) missing += s.block[b];
            if (missing && (missing > 1 || s.p[i].s[j].size > 1)) return false;
        }
    return true;
}

struct Job { State s; int cuts; };

template <class F> static void next(const Job &x, F f) {
    const State &s = x.s;
    if (x.cuts)
        for (int i = 0; i < s.piles; i++)
            for (int k = 1; k < s.p[i].size; k++) {
                if (!s.ops && k > n / 2) break;     // the rest are reflections
                f(Job{cut(s, i, k), x.cuts - 1});
            }
    if (s.piles > 1 && (x.cuts || s.piles > 2))
        for (int i = 0; i < s.piles; i++)
            for (int j = 0; j < s.piles; j++)
                if (i != j && !(i > j && s.p[i].size + s.p[j].size <= cap))    // riffled: order is lost
                    f(Job{stack(s, i, j), x.cuts});
}

static void run(const Job &x, long &ends, vector<State> &out) {
    if (!x.cuts && x.s.piles == 2) {
        ends++;
        if (hard(x.s)) out.push_back(x.s);
        return;
    }
    next(x, [&](const Job &y) { run(y, ends, out); });
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    n = atoi(argv[1]);
    cap = atoi(argv[2]);
    int cuts = atoi(argv[3]);
    if (cuts < 1 || cuts > 6 || n < 2) return 2;
    Job start{State(), cuts};
    start.s.piles = start.s.blocks = 1;
    start.s.block[0] = n;
    start.s.p[0].push({n, 1, false});
    vector<Job> jobs;
    next(start, [&](const Job &x) {
        if (x.cuts) next(x, [&](const Job &y) { jobs.push_back(y); });
        else jobs.push_back(x);
    });
    long ends = 0, found = 0;
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : ends, found)
    for (size_t i = 0; i < jobs.size(); i++) {
        vector<State> out;
        run(jobs[i], ends, out);
        found += out.size();
#pragma omp critical
        for (auto &s : out) {
            for (int q = 0; q < s.ops; q++) printf("%d %d %d ", s.op[q][0], s.op[q][1], s.op[q][2]);
            puts("");
        }
    }
    fprintf(stderr, "%ld %ld\n", ends, found);
}
