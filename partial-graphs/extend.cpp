// Is there room for even one more point? Complete search, using only a list of joins (made by check.py --edges).
//   g++ -O2 -o extend extend.cpp && ./extend T < joins.txt        T = number of branches
// A point of a further branch has exactly one neighbour in each of the T branches. Those T points must be pairwise unjoined
// and have no common neighbour already, or a triangle or a 4-cycle appears. The program looks for such a choice of T points.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long Set;                      // a set of points of one branch: 56 bits
int T;
vector<vector<Set>> bad;                             // bad[u][b]: points of branch b that cannot be chosen together with u
long long steps = 0;
bool go(vector<Set> room, Set open) {
  if (!open) return true;
  ++steps;
  int b = -1, least = 99;
  for (int j = 0; j < T; j++) if (open >> j & 1) { int k = __builtin_popcountll(room[j]); if (k < least) least = k, b = j; }
  if (!least) return false;
  open &= ~(1ull << b);
  for (Set m = room[b]; m; m &= m - 1) {
    int u = 56 * b + __builtin_ctzll(m);
    vector<Set> next = room;
    for (int j = 0; j < T; j++) next[j] &= ~bad[u][j];
    if (go(next, open)) return true;
  }
  return false;
}
int main(int argc, char** argv) {
  T = atoi(argv[1]);
  vector<vector<int>> nb(56 * T);
  int u, v;
  while (cin >> u >> v) nb.at(u).push_back(v), nb.at(v).push_back(u);
  bad.assign(56 * T, vector<Set>(T, 0));
  for (int a = 0; a < 56 * T; a++) for (int b : nb[a]) {
    bad[a][b / 56] |= 1ull << (b % 56);
    for (int c : nb[b]) if (c != a) bad[a][c / 56] |= 1ull << (c % 56);
  }
  bool found = go(vector<Set>(T, (1ull << 56) - 1), (1ull << T) - 1);
  printf("%s (%lld steps)\n", found ? "a further point FITS" : "no further point fits", steps);
}
