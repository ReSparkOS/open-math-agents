#include <array>
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <random>
#include <vector>

using namespace std;
struct Triple { int x,y,z; };
int main(int argc,char** argv) {
  const int trials=argc>1?atoi(argv[1]):300, lifespan=argc>2?atoi(argv[2]):5000;
  const int fixed=argc>3?atoi(argv[3]):-1;
  mt19937 rng(552143);
  vector<array<int,5>> palettes={{0,1,2,4,5},{0,1,2,3,5},{0,1,2,3,4},{0,1,2,3,6},{0,1,2,3,7},{0,1,2,4,7}};
  vector<Triple> rows;
  vector<int> inc[35];
  for(int x=0;x<35;x++) for(int z=x+1;z<35;z++){
    int y=((x+z)*18)%35, t=rows.size();
    rows.push_back({x,y,z});
    for(int a:{x,y,z}) inc[a].push_back(t);
  }
  int best=1000;
  for(int trial=0;trial<trials;trial++){
    int p=fixed<0?(trial%12<7?0:(trial%12-6)):fixed;
    auto palette=palettes[p];
    int c[35], clash[35][5]{},tabu[35][5]{}, end[5][5]{},mid[5][5]{};
    int rank[11]; fill(rank,rank+11,5);
    for(int j=0;j<5;j++)rank[palette[j]]=j;
    for(int a=0;a<5;a++)for(int b=0;b<5;b++){
      end[a][b]=rank[(22+2*palette[a]-palette[b])%11];
      mid[a][b]=rank[(6*(palette[a]+palette[b]))%11];
    }
    for(int i=0;i<35;i++)c[i]=rng()%5;
    auto update=[&](Triple t,int sign){
      int a=end[c[t.y]][c[t.z]], b=mid[c[t.x]][c[t.z]], d=end[c[t.y]][c[t.x]];
      if(a<5)clash[t.x][a]+=sign;
      if(b<5)clash[t.y][b]+=sign;
      if(d<5)clash[t.z][d]+=sign;
    };
    for(auto t:rows)update(t,1);
    int cost=0;
    for(int i=0;i<35;i++)cost+=clash[i][c[i]];
    cost/=3;
    int run_best=cost, last=0;
    for(int k=1;k<=lifespan;k++){
      if(cost<best){
        best=cost;
        printf("violations %d trial %d step %d palette",cost,trial,k);
        for(int v:palette)printf(" %d",v);
        printf(" word");
        for(int j:c)printf(" %d",palette[j]);
        printf("\n");fflush(stdout);
        if(!cost)return 0;
      }
      if(cost<run_best){run_best=cost;last=k;}
      int bi=-1,bj=-1,bestd=100,n=0;
      for(int i=0;i<35;i++)if(clash[i][c[i]]>0)for(int j=0;j<5;j++)if(c[i]!=j){
        int d=clash[i][j]-clash[i][c[i]];
        if(tabu[i][j]>k && cost+d>=run_best)continue;
        if(d<bestd){bestd=d;n=0;}
        if(d==bestd && rng()%++n==0){bi=i;bj=j;}
      }
      if(bi<0 || k-last>800){last=k;bi=rng()%35;bj=(c[bi]+1+rng()%4)%5;bestd=clash[bi][bj]-clash[bi][c[bi]];}
      for(int t:inc[bi])update(rows[t],-1);
      tabu[bi][c[bi]]=k+3+rng()%(5+cost/3);
      c[bi]=bj; cost+=bestd;
      for(int t:inc[bi])update(rows[t],1);
    }
  }
  printf("heuristic completed without exact solution; minimum %d\n",best);
}
