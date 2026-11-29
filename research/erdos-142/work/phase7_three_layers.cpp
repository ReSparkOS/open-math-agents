// Build the affine catalogue from phase7_seven_orbits.txt and test 7x7x3.
// g++ -O3 -std=c++17 work/phase7_three_layers.cpp -o /tmp/three
// /tmp/three work/phase7_seven_orbits.txt
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using M=std::uint64_t;
constexpr M FULL=(M(1)<<49)-1;
M bit(int x){return M(1)<<x;}
int first(M x){return __builtin_ctzll(x);}
int pc(M x){return __builtin_popcountll(x);}
int mod(int x){return (x%7+7)%7;}
int id(int x,int y){return 7*mod(x)+mod(y);}
int plus(int x,int y,int mult=1){return id(x/7+mult*(y/7),x%7+mult*(y%7));}
int times(int x,int n){return id(n*(x/7),n*(x%7));}
std::array<M,7> lo;
std::array<int,128> revRow;
M shift(M x,int j){
    int dx=j/7,dy=j%7;
    x=((x&lo[dy])<<dy)|((x&~lo[dy])>>(7-dy));
    return ((x<<(7*dx))&FULL)|(x>>(49-7*dx));
}
M minusM(M x){
    M y=0;
    for(int a=0;a<7;++a)y|=M(revRow[(x>>(7*a))&127])<<(7*mod(-a));
    return y;
}
struct Config{M set,high;};
std::vector<Config> reps;
std::vector<M> all;
std::vector<M> highZero;
void catalog(){
    for(int j=0;j<7;++j)for(int i=0;i<7;++i)
        lo[j]|=M((1<<(7-j))-1)<<(7*i);
    for(int w=0;w<128;++w)for(int j=0;j<7;++j)if(w&(1<<j))revRow[w]|=1<<mod(-j);
    for(auto r:reps){
        std::vector<M> orb;
        for(int a=0;a<7;++a)for(int b=0;b<7;++b)
        for(int c=0;c<7;++c)for(int d=0;d<7;++d)if(mod(a*d-b*c)){
            M m=0,h=0;
            for(M z=r.set;z;z&=z-1){
                int v=first(z),p=id(a*(v/7)+b*(v%7),c*(v/7)+d*(v%7));
                m|=bit(p);
                if(r.high&bit(v))h|=bit(p);
            }
            for(int j=0;j<49;++j)orb.push_back(shift(m,j));
            for(M z=h;z;z&=z-1)highZero.push_back(shift(m,times(first(z),-1)));
        }
        std::sort(orb.begin(),orb.end());
        orb.erase(std::unique(orb.begin(),orb.end()),orb.end());
        all.insert(all.end(),orb.begin(),orb.end());
    }
    std::sort(highZero.begin(),highZero.end());
    highZero.erase(std::unique(highZero.begin(),highZero.end()),highZero.end());
    std::cout<<"catalogue "<<all.size()<<" highZero "<<highZero.size()<<std::endl;
}
bool feasible(std::array<M,3> s){
    while(s[0]||s[1]||s[2]){
        std::array<M,3> neg={minusM(s[0]),minusM(s[1]),minusM(s[2])};
        std::array<M,3> frozen=s;
        for(int g=0;g<3;++g)for(M pts=s[g];pts;pts&=pts-1){
            int y=first(pts),twice=times(y,2);
            if((s[g]&shift(neg[g],twice))!=bit(y))continue;
            int j=(g+1)%3,k=(g+2)%3;
            if(!(s[j]&shift(neg[k],twice)))frozen[g]^=bit(y);
        }
        if(s==frozen)return false;
        s=frozen;
    }
    return true;
}
int main(int argc,char**argv){
    if(argc<2)return 2;
    std::ifstream in(argv[1]);
    Config r;
    while(in>>r.set>>r.high)reps.push_back(r);
    if(reps.size()!=89)return 3;
    catalog();
    std::array<std::uint64_t,50> hist={};
    std::uint64_t tests=0,qualifying=0;
    std::unordered_set<M> distinctFirst;
    std::ofstream partners,triples;
    if(argc==4){
        partners.open(argv[2]);
        triples.open(argv[3]);
        if(!partners||!triples)return 4;
    }
    for(auto b:reps){
        for(M d:all)if(!(d&b.set)){
            M holes=0;
            for(int a=0;a<49;++a)if(!(b.set&shift(d,times(a,2))))holes|=bit(a);
            ++hist[pc(holes)];
            if(holes!=1){
                std::cerr<<"Unexpected non-singleton first-layer freedom\n";
                return 5;
            }
            if(partners.is_open())partners<<b.set<<' '<<d<<' '<<holes<<'\n';
            for(M choices=b.high;choices;choices&=choices-1){
                int b0=first(choices);
                for(int t=0;t<49;++t){
                    M forbidden=shift(d,plus(times(b0,2),t,3))&~bit(0);
                    for(M a:highZero){
                        ++tests;
                        if(a&forbidden)continue;
                        ++qualifying;
                        distinctFirst.insert(a);
                        M second=shift(b.set,t),third=shift(minusM(d),times(t,-1));
                        if(triples.is_open())triples<<a<<' '<<second<<' '<<third<<'\n';
                        if(feasible({a,second,third})){
                            std::cout<<"FEASIBLE 57 "<<a<<' '<<second<<' '<<third<<'\n';
                            return 0;
                        }
                    }
                }
            }
        }
    }
    for(int i=0;i<50;++i)if(hist[i])std::cout<<"disjoint pairs with "<<i<<" exposed shifts: "<<hist[i]<<'\n';
    std::cout<<"First-two tests "<<tests<<" passing "<<qualifying<<" distinct first masks "
             <<distinctFirst.size()<<"; NO 57-POINT SET\n";
}
