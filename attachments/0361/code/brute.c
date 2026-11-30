/* Independent brute force: enumerate ALL peelable subsets of G = Z/m1 x ... x Z/mr
   (|G| <= 63) by DFS (peelable sets are closed under subsets, so every peelable
   set is reached by adding points in increasing index order through peelable sets).
   Prints the number of peelable sets of each size and the maximum size.
   Peelable: can be emptied by repeatedly deleting points that are not the midpoint
   of two distinct points of the current set (paper Lemma 10.1). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
int n, r, mods[8];
int npairs[64]; u64 pairs[64][64*32];
long long cnt[65];
static int coord(int i,int t){ for(int s=r-1;s>t;s--) i/=mods[s]; return i%mods[t]; }
static int peelable(u64 F){
  u64 cur=F;
  while(cur){
    u64 rem=0, x=cur;
    while(x){ int j=__builtin_ctzll(x); x&=x-1;
      int exp=1; for(int q=0;q<npairs[j];q++) if((pairs[j][q]&cur)==pairs[j][q]){exp=0;break;}
      if(exp) rem|=1ULL<<j; }
    if(!rem) return 0;
    cur&=~rem;
  }
  return 1;
}
static void dfs(u64 F,int next,int size){
  cnt[size]++;
  for(int p=next;p<n;p++){ u64 G=F|(1ULL<<p); if(peelable(G)) dfs(G,p+1,size+1); }
}
int main(int argc,char**argv){
  r=argc-1; n=1; for(int t=0;t<r;t++){mods[t]=atoi(argv[t+1]); n*=mods[t];}
  if(n>63){fprintf(stderr,"too big\n");return 1;}
  for(int i=0;i<n;i++) for(int k=i+1;k<n;k++){
    int y=0; for(int t=0;t<r;t++){ int m=mods[t]; int s=(coord(i,t)+coord(k,t))%m;
      /* midpoint: find c with 2c = s mod m by search (no modular inverse shortcut) */
      int c=0; while((2*c)%m!=s) c++; y=y*m+c; }
    pairs[y][npairs[y]++]=(1ULL<<i)|(1ULL<<k);
  }
  dfs(0,0,0);
  int mx=0; for(int s=0;s<=n;s++) if(cnt[s]){ printf("size %d: %lld\n",s,cnt[s]); mx=s; }
  printf("max %d\n",mx);
}
