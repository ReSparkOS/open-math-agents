// ksearch.c -- simulated annealing for K(m):
// integer sequences f(0..m-1) with no zero second difference f(j-d)+f(j+d)-2f(j) at any (j,d),
// maximizing the number of (j,d) with f(j-d)+f(j+d)-2f(j) = 1.
// usage: ksearch m seed iters [T0 T1 lambda]
// prints: best unit count, then the sequence (normalized f(0)=f(1)=0).
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>

typedef long long ll;
#define VMAX (1LL<<40)
static int m;
static ll f[2048], bestf[2048];
static uint64_t rs;
static inline uint64_t rnd(void){ rs ^= rs<<13; rs ^= rs>>7; rs ^= rs<<17; return rs; }
static inline double urand(void){ return (rnd()>>11)*(1.0/9007199254740992.0); }

static void contrib(int i, ll v, int *u, int *z){
  int U=0,Z=0; ll D;
  for(int d=1; i-d>=0 && i+d<m; d++){ D=f[i-d]+f[i+d]-2*v; if(D==1)U++; else if(D==0)Z++; }
  for(int d=1; i+2*d<m; d++){ D=v+f[i+2*d]-2*f[i+d]; if(D==1)U++; else if(D==0)Z++; }
  for(int d=1; i-2*d>=0; d++){ D=f[i-2*d]+v-2*f[i-d]; if(D==1)U++; else if(D==0)Z++; }
  *u=U; *z=Z;
}
static void full(int *u, int *z){
  int U=0,Z=0;
  for(int j=0;j<m;j++) for(int d=1;j-d>=0&&j+d<m;d++){ ll D=f[j-d]+f[j+d]-2*f[j]; if(D==1)U++; else if(D==0)Z++; }
  *u=U; *z=Z;
}
static void normalize(ll *g){
  ll a=g[0], b=g[1]-g[0];
  for(int i=0;i<m;i++) g[i]-=a+b*i;
}
int main(int argc,char**argv){
  if(argc<4){fprintf(stderr,"usage\n");return 1;}
  m=atoi(argv[1]); rs=0x9E3779B97F4A7C15ULL ^ (uint64_t)atoll(argv[2])*0xD1B54A32D192ED03ULL; if(!rs)rs=1;
  long long iters=atoll(argv[3]);
  double T0=argc>4?atof(argv[4]):2.0, T1=argc>5?atof(argv[5]):0.05, lam=argc>6?atof(argv[6]):1.5;
  for(int k=0;k<20;k++) rnd();
  for(int i=0;i<m;i++) f[i]=(ll)i*(i-1)/2;          // start: Delta_d = d^2, zero-free
  int U,Z; full(&U,&Z);
  int bestU=(Z==0)?U:-1; memcpy(bestf,f,sizeof(ll)*m);
  double E=U-lam*Z;
  for(long long it=0; it<iters; it++){
    double T=T0*pow(T1/T0,(double)it/iters);
    int i=rnd()%m; ll v;
    double r=urand();
    if(r<0.75){
      // targeted: choose a random triple through i and make it a unit
      int nm=0,nl=0,nr=0;
      nm = (i<m-1-i?i:m-1-i);
      nl = (m-1-i)/2; nr = i/2;
      int tot=nm+nl+nr; if(tot==0) continue;
      int k=rnd()%tot;
      if(k<nm){ int d=k+1; ll s=f[i-d]+f[i+d]-1; if(s&1) continue; v=s/2; }
      else if(k<nm+nl){ int d=k-nm+1; v=2*f[i+d]-f[i+2*d]+1; }
      else { int d=k-nm-nl+1; v=2*f[i-d]-f[i-2*d]+1; }
    } else {
      int dl=(int)(rnd()%7)-3; if(dl==0) dl=4; v=f[i]+dl;
    }
    if(v==f[i]) continue;
    if(v>VMAX||v<-VMAX) continue;   // keep |f| small: no 64-bit overflow anywhere
    int u0,z0,u1,z1; contrib(i,f[i],&u0,&z0); contrib(i,v,&u1,&z1);
    double dE=(u1-u0)-lam*(z1-z0);
    if(dE>=0 || urand()<exp(dE/T)){
      f[i]=v; U+=u1-u0; Z+=z1-z0; E+=dE;
      if(Z==0 && U>bestU){ bestU=U; memcpy(bestf,f,sizeof(ll)*m); }
    }
    if((it&4095)==0){ normalize(f);
      int bad=0; for(int k=0;k<m;k++) if(f[k]>(1LL<<52)||f[k]<-(1LL<<52)) bad=1;
      if(bad){ memcpy(f,bestf,sizeof(ll)*m); full(&U,&Z); E=U-lam*Z; }   // never let values approach overflow
    }
  }
  normalize(bestf); memcpy(f,bestf,sizeof(ll)*m); full(&U,&Z);
  printf("m=%d best=%d check_units=%d zeros=%d\n",m,bestU,U,Z);
  for(int i=0;i<m;i++) printf("%lld%c",bestf[i],i==m-1?'\n':' ');
  return 0;
}
