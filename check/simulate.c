/* The bin-deletion game with d-split.
 *
 *   cc -O2 -o simulate simulate.c
 *   ./simulate n d adversary start draw seeds
 *
 * adversary  full    delete a fullest bin
 *            keep    delete a second fullest bin, so that the fullest one stays
 *            light   delete a lightest bin among those with at least two balls
 * start      one     one ball in every bin
 *            random  every ball in an independent uniform bin
 * draw       indep   the d groups go to independent uniform survivors
 *            diff    to d different survivors while at least d are left
 *
 * Prints for some numbers r of bins left: moves per ball (mean, least and
 * largest value over the seeds) and the largest load seen so far in any bin
 * (median and largest value over the seeds).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t st;
static uint64_t next(void) { /* splitmix64 */
  uint64_t z = (st += 0x9e3779b97f4a7c15ull);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
  return z ^ (z >> 31);
}
static uint32_t below(uint32_t m) { /* exactly uniform on 0..m-1 */
  uint64_t lim = UINT64_MAX - UINT64_MAX % m, x;
  do x = next(); while (x >= lim);
  return (uint32_t)(x % m);
}

static int n, d, top, alive;
static int *load, *bin, *place;    /* bin[0..alive-1] live bins, place = index */
static int *head, *fwd, *back;     /* doubly linked lists of live bins by load */

static void out(int b) {
  if (back[b] >= 0) fwd[back[b]] = fwd[b]; else head[load[b]] = fwd[b];
  if (fwd[b] >= 0) back[fwd[b]] = back[b];
}
static void in(int b) {
  int l = load[b];
  back[b] = -1; fwd[b] = head[l];
  if (head[l] >= 0) back[head[l]] = b;
  head[l] = b;
  if (l > top) top = l;
}
static int fullest(void) { while (head[top] < 0) top--; return head[top]; }
static int second(void) {
  int b = fullest(), l = top;
  if (alive == 1) return b;
  if (fwd[b] >= 0) return fwd[b];
  if (alive < 4096) {              /* few bins left, look at all of them */
    int best = -1;
    for (int i = 0; i < alive; i++)
      if (bin[i] != b && (best < 0 || load[bin[i]] > load[best])) best = bin[i];
    return best;
  }
  do l--; while (head[l] < 0);
  return head[l];
}
static int light(void) {
  for (int l = 2; l <= top; l++) if (head[l] >= 0) return head[l];
  return fullest();
}

static int cmp(const void *a, const void *b) {
  double x = *(const double *)a, y = *(const double *)b;
  return (x > y) - (x < y);
}

int main(int c, char **v) {
  if (c != 7) { fprintf(stderr, "usage: see the head of simulate.c\n"); return 1; }
  n = atoi(v[1]); d = atoi(v[2]);
  int seeds = atoi(v[6]), diff = !strcmp(v[5], "diff"), one = !strcmp(v[4], "one");
  size_t w = sizeof(int) * (size_t)n;
  load = malloc(w); bin = malloc(w); place = malloc(w); fwd = malloc(w); back = malloc(w);
  head = malloc(w + sizeof(int));
  int *to = malloc(sizeof(int) * (size_t)d);
  int stops[64], ns = 0;
  stops[ns++] = n / 2;
  for (int r = n / 10; r > 1; r /= 10) stops[ns++] = r;
  stops[ns++] = 1;
  double *mv = malloc(sizeof(double) * 64 * seeds), *pk = malloc(sizeof(double) * 64 * seeds);

  for (int seed = 0; seed < seeds; seed++) {
    st = 1000003ull * (uint64_t)(seed + 1);
    memset(load, 0, w);
    for (int i = 0; i < n; i++) load[one ? i : (int)below(n)]++;
    for (int l = 0; l <= n; l++) head[l] = -1;
    top = 0; alive = n;
    for (int i = 0; i < n; i++) { bin[i] = place[i] = i; in(i); }
    int64_t moves = 0;
    int peak = top, k = 0;
    while (alive > 1) {
      int b = v[3][0] == 'f' ? fullest() : v[3][0] == 'k' ? second() : light();
      int q = load[b];
      out(b);
      alive--;
      bin[place[b]] = bin[alive]; place[bin[alive]] = place[b];
      moves += q;
      for (int j = 0; j < d; j++) {  /* all destinations before any landing */
        int again;
        do {
          to[j] = bin[below(alive)]; again = 0;
          if (diff && alive >= d)
            for (int i = 0; i < j; i++) if (to[i] == to[j]) again = 1;
        } while (again);
      }
      for (int j = 0; j < d; j++) {
        int y = q / d + (j < q % d);
        if (!y) continue;
        out(to[j]); load[to[j]] += y; in(to[j]);
      }
      if (top > peak) peak = top;    /* top never misses a new largest load */
      while (k < ns && alive == stops[k]) {
        mv[k * seeds + seed] = (double)moves / n; pk[k * seeds + seed] = peak; k++;
      }
    }
  }
  printf("n %d d %d adversary %s start %s draw %s seeds %d\n", n, d, v[3], v[4], v[5], seeds);
  printf("%9s %10s %10s %10s %10s %10s\n", "r", "moves/n", "least", "most", "peak med", "peak max");
  for (int k = 0; k < ns; k++) {
    double s = 0, *m = mv + k * seeds, *p = pk + k * seeds;
    for (int i = 0; i < seeds; i++) s += m[i];
    qsort(m, seeds, sizeof *m, cmp); qsort(p, seeds, sizeof *p, cmp);
    printf("%9d %10.3f %10.3f %10.3f %10.0f %10.0f\n", stops[k], s / seeds, m[0], m[seeds - 1],
           p[seeds / 2], p[seeds - 1]);
  }
  return 0;
}
