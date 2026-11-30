// maxcaps.c -- r_3(N) and ALL maximum 3-AP-free subsets of {0..N-1}, N = 1..NMAX (NMAX <= 64).
// DFS over positions in increasing order; when x is added, every y = 2x - a (a chosen, y < N) is forbidden.
// Bound: count + r3[N - i] >= target, where r3 of a suffix of length L equals r3[L] (translation).
// output: lines "N r3 count" then one line per maximum set (elements in increasing order) when -p is given.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64;
static int N, target, r3[70];
static long long found;
static int printsets;
static FILE *out;
static int best;               // used in "find" mode
static int elems[70];

static void dfs(int i, u64 chosen, u64 forb, int cnt, int mode){
  if(mode==0){ if(cnt+r3[N-i] <= best) return; }       // find mode: need strictly better than best
  else { if(cnt+r3[N-i] < target) return; }            // enumerate mode: need >= target
  if(i==N){
    if(mode==0){ if(cnt>best) best=cnt; }
    else if(cnt==target){ found++; if(printsets){ for(int k=0;k<cnt;k++) fprintf(out,"%d%c",elems[k],k==cnt-1?'\n':' '); } }
    return;
  }
  if(!((forb>>i)&1)){
    // include i
    u64 nf=forb; u64 c=chosen;
    while(c){ int a=__builtin_ctzll(c); c&=c-1; int y=2*i-a; if(y<N) nf|=(1ULL<<y); }
    elems[cnt]=i;
    dfs(i+1, chosen|(1ULL<<i), nf, cnt+1, mode);
    if(mode==0 && best>=cnt+r3[N-i]) return;            // cannot improve by excluding
  }
  dfs(i+1, chosen, forb, cnt, mode);
}

int main(int argc,char**argv){
  int NMAX=atoi(argv[1]); printsets=(argc>2); out=stdout;
  r3[0]=0;
  for(N=1;N<=NMAX;N++){
    // r3[N] is r3[N-1] or r3[N-1]+1; and r3 of any suffix length < N is known
    r3[N]=r3[N-1]+1;          // optimistic value used only for the bound at i=0 (suffix length N)
    best=r3[N-1];             // we know a set of size r3[N-1] exists
    dfs(0,0,0,0,0);
    r3[N]=best;
    target=best; found=0;
    if(printsets) fprintf(out,"N %d r3 %d\n",N,r3[N]);
    dfs(0,0,0,0,1);
    fprintf(printsets?out:stdout,"# N=%d r3=%d maximum_sets=%lld\n",N,r3[N],found);
    fflush(out);
  }
  return 0;
}
