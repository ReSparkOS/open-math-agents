// Independent fixed-mask join for the 19-layer-high cases of 56 in F7² x F3.
// g++ -std=c++17 -O3 -march=native phase8_mixed56_join.cpp -o join
// ./join phase7_seven_orbits.txt partners.tsv
// Partner format is B, its exposed sites, D, its exposed sites, cross holes.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <unordered_set>
#include <vector>
using M=std::uint64_t;
constexpr M one(int x){return M(1)<<x;}
constexpr M full=one(49)-1;
int fst(M s){return __builtin_ctzll(s);}
int sz(M s){return __builtin_popcountll(s);}
int mod(int x){return (x%7+7)%7;}
int line(int x,int k,int y,int l){return 7*mod(k*(x/7)+l*(y/7))+mod(k*(x%7)+l*(y%7));}
int sum7[49][49],sub7[49][49],mul7[7][49],reflect7[49][49];
std::vector<std::array<unsigned char,49>> linear,inverse;
int basis[49][49];
void init(){
    for(int x=0;x<49;x++)for(int y=0;y<49;y++){
        sum7[x][y]=line(x,1,y,1);sub7[x][y]=line(x,1,y,-1);
        reflect7[x][y]=line(x,2,y,-1);
        if(y<7)mul7[y][x]=line(x,y,0,0);
    }
    for(int a=0;a<49;a++)for(int b=0;b<49;b++){
        if(!mod((a/7)*(b%7)-(a%7)*(b/7)))continue;
        std::array<unsigned char,49> g{},inv{};
        for(int x=0;x<49;x++){g[x]=line(a,x/7,b,x%7);inv[g[x]]=x;}
        basis[inv[7]][inv[1]]=linear.size();
        linear.push_back(g);inverse.push_back(inv);
    }
}
M aff(M s,int k,int t){M r=0;for(;s;s&=s-1)r|=one(sum7[mul7[k][fst(s)]][t]);return r;}
M transform(M s,const std::array<unsigned char,49>& g){M r=0;for(;s;s&=s-1)r|=one(g[fst(s)]);return r;}
M exposed(M s){
    M out=s;
    for(M p=s;p;p&=p-1){
        int y=fst(p);
        for(M q=s^one(y);q;q&=q-1)if(s&one(reflect7[y][fst(q)])){out^=one(y);break;}
    }
    return out;
}
bool crossed(M x,M z,int middle){
    for(;x;x&=x-1)if(z&one(reflect7[middle][fst(x)]))return true;
    return false;
}
// Site 0 and the proposed second site have already been proved removable.
// Only internally exposed sites can peel. Test those using cross-layer rows
// directly on physical group coordinates; cache exposures of unchanged layers.
bool peels(std::array<M,3> s,std::array<M,3> highs){
    while(s[0]||s[1]||s[2]){
        std::array<M,3> drop{};
        for(int k=0;k<3;k++)for(M z=highs[k];z;z&=z-1){
            int y=fst(z);
            if(!crossed(s[(k+1)%3],s[(k+2)%3],y))drop[k]|=one(y);
        }
        if(!(drop[0]|drop[1]|drop[2]))return false;
        for(int k=0;k<3;k++)if(drop[k]){s[k]^=drop[k];highs[k]=exposed(s[k]);}
    }
    return true;
}
struct Canon{M mask=full;int g=0,offset=0;};
Canon canon(M d,M top){
    Canon best;
    for(M p=top;p;p&=p-1){
        int a=fst(p);
        for(M r=exposed(d^one(a));r;r&=r-1){
            int u=sub7[fst(r)][a];
            for(M q=d;q;q&=q-1){
                int v=sub7[fst(q)][a];
                if(!mod((u/7)*(v%7)-(u%7)*(v/7)))continue;
                int g=basis[u][v],shift=mul7[6][linear[g][a]];
                M trial=aff(transform(d,linear[g]),1,shift);
                if(trial<best.mask)best={trial,g,shift};
            }
        }
    }
    if(best.mask==full)std::abort();
    return best;
}
struct Anchor{M mask,high_after_zero;};
std::vector<Anchor> anchors;
std::array<std::vector<int>,4096> prefix;
using List=std::array<std::vector<int>,49>;
void make_anchors(const std::vector<std::array<M,2>>& reps){
    std::unordered_set<M> unique;
    for(auto r:reps){
        if(exposed(r[0])!=r[1])std::abort();
        for(M h=r[1];h;h&=h-1){
            M anchored=aff(r[0],1,mul7[6][fst(h)]);
            for(const auto& g:linear)unique.insert(transform(anchored,g));
        }
    }
    for(M s:unique){
        if(!(exposed(s)&1))std::abort();
        prefix[(s>>1)&4095].push_back(anchors.size());
        anchors.push_back({s,exposed(s^1)});
    }
}
// Meet on 12 coordinate bits. Enumerate only first-block patterns which
// avoid the forbidden mask, then test the remaining 36 bits directly.
List lookup(M base){
    List out;
    for(int v=0;v<49;v++){
        M forbidden=aff(base,1,v)&~M(1);
        int allowed=4095^((forbidden>>1)&4095);
        for(int k=allowed;;k=(k-1)&allowed){
            for(int i:prefix[k])if(!(anchors[i].mask&forbidden))out[v].push_back(i);
            if(!k)break;
        }
    }
    return out;
}
struct Partner{M b,bt,d,dt;Canon form;};
int main(int argc,char**argv){
    if(argc!=3)return 2;
    auto start=std::chrono::steady_clock::now();
    auto sec=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
    init();
    std::ifstream cat(argv[1]),input(argv[2]);
    std::vector<std::array<M,2>> reps;
    M b,bt,d,dt,holes;
    while(cat>>b>>bt)reps.push_back({b,bt});
    if(reps.size()!=89)return 3;
    make_anchors(reps);
    if(anchors.size()!=217728)return 4;
    std::map<M,std::vector<Partner>> groups;
    std::set<std::array<M,2>> seen;
    while(input>>b>>bt>>d>>dt>>holes){
        if((b&d)||sz(b)!=19||sz(d)!=18||exposed(d)!=dt||exposed(b)!=bt||
            !seen.insert({b,d}).second)return 5;
        M H=0;
        for(int y=0;y<49;y++)if(!(b&aff(d,1,mul7[2][y])))H|=one(y);
        if(H!=1||H!=holes)return 6;
        Canon f=canon(d,dt);
        groups[f.mask].push_back({b,bt,d,dt,f});
    }
    if(seen.size()!=84268)return 7;
    std::cout<<"unique partners "<<seen.size()<<" affine deficient-mask groups "<<groups.size()
             <<" anchored 19-masks "<<anchors.size()<<" preparation seconds "<<sec()<<std::endl;
    std::uint64_t large=0,small=0,wins=0,n=0;
    std::map<M,List> small_cache;
    for(auto& entry:groups){
        auto large_lists=lookup(entry.first);
        for(auto& p:entry.second){
            auto it=small_cache.find(p.b);
            if(it==small_cache.end())it=small_cache.emplace(p.b,lookup(aff(p.b,6,0))).first;
            for(int t=0;t<49;t++){
                M B=aff(p.b,1,t),C=aff(p.d,6,mul7[6][t]);
                M hb=aff(p.bt,1,t),hc=aff(p.dt,6,mul7[6][t]);
                for(int branch=0;branch<2;branch++){
                    for(M h=branch?hc:hb;h;h&=h-1){
                        int y=fst(h);
                        M opposite=branch?B:C;
                        M forbid=aff(opposite,6,mul7[2][y])&~M(1);
                        M b2=B,c2=C,hb2=hb,hc2=hc;
                        if(branch){c2^=one(y);hc2=exposed(c2);}
                        else{b2^=one(y);hb2=exposed(b2);}
                        int offset=branch?sub7[mul7[2][y]][t]:sum7[mul7[2][y]][t];
                        int q=branch?offset:sub7[linear[p.form.g][offset]][p.form.offset];
                        auto& candidates=branch?it->second[q]:large_lists[q];
                        for(int i:candidates){
                            M a=anchors[i].mask,ah=anchors[i].high_after_zero;
                            if(!branch){a=transform(a,inverse[p.form.g]);ah=transform(ah,inverse[p.form.g]);}
                            if((a&forbid)||!(a&1))return 8;
                            if(branch)++small;else ++large;
                            if(peels({a^1,b2,c2},{ah,hb2,hc2})){
                                ++wins;std::cout<<"WITNESS "<<a<<' '<<B<<' '<<C<<std::endl;
                            }
                        }
                    }
                }
            }
        }
        if(++n%500==0)std::cout<<"groups "<<n<<" large "<<large<<" small "<<small
            <<" elapsed "<<sec()<<std::endl;
    }
    std::cout<<"all groups "<<n<<" large "<<large<<" small "<<small<<" admissible "
             <<wins<<" total seconds "<<sec()<<std::endl;
    return wins?9:0;
}
