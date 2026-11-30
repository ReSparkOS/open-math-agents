// Unbounded exact affine-incidence search for ordinary rounded midpoints.
// g++ -O3 -std=c++20 phase40_dual_incidence_fast.cpp -o check && ./check 8
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <vector>

using I = std::int64_t;
using Mask = std::uint64_t;
using Vec = std::array<I,10>;
using Model = std::array<Vec,10>;
struct Row { int i,j,k; Mask pair; };
struct Choice { Vec eq; int row; };
struct Search {
    int m, target;
    std::vector<Row> rows;
    std::vector<Mask> cuts;
    std::uint64_t nodes = 0;
    I narrow(__int128 v) {
        // Keeping every stored value within this range makes the subsequent
        // sum/difference of four stored terms safe in int64 arithmetic.
        constexpr I bound=std::numeric_limits<I>::max()/8;
        if(v>bound || v< -bound) throw std::overflow_error("integer range");
        return static_cast<I>(v);
    }
    Search(int n,int t):m(n),target(t) {
        Mask pair=1;
        for(int i=0;i<m;i++) for(int k=i+1;k<m;k++,pair<<=1)
            for(int j=i;j<k;j++) if(i!=j || k==i+1) rows.push_back({i,j,k,pair});
        std::stable_sort(rows.begin(), rows.end(), [](Row a,Row b){
            if((a.i==a.j)!=(b.i==b.j)) return a.i!=a.j;
            return a.k-a.i>b.k-b.i;
        });
        for(int parity=0;parity<(1<<m);parity+=2) {
            Mask cut=0;
            for(auto r:rows) if(((parity>>r.i)^(parity>>r.k))&1) cut|=r.pair;
            if(std::popcount(cut)>=target) cuts.push_back(cut);
        }
    }
    bool enough(Mask known,Mask possible) {
        if(std::popcount(known|possible)<target) return false;
        for(Mask c:cuts) if(!(known&~c) && std::popcount(c&(known|possible))>=target) return true;
        return false;
    }
    void visit(const Model &a,int d,I denom,const std::array<bool,150> &excluded) {
        nodes++;
        for(int i=0;i<m;i++){
            I div=denom; for(int j=1;j<d;j++) div=std::gcd(div,a[i][j]);
            if(a[i][0]%div) return;
        }
        for(int i=0;i<m;i++) for(int j=i+1;j<m;j++){
            if(std::equal(a[i].begin()+1,a[i].begin()+d,a[j].begin()+1)){
                I diff=a[j][0]-a[i][0];
                if(diff%denom || (__int128)diff<(__int128)(j-i)*denom) return;
            }
        }
        std::array<Choice,150> options;
        int used=0;
        Mask known=0, possible=0;
        for(int id=0;id<(int)rows.size();id++){
            auto [i,j,k,bit]=rows[id];
            Vec eq; I div=0;
            for(int l=0;l<d;l++){
                eq[l]=a[i][l]-2*a[j][l]+a[k][l];
                if(l) div=std::gcd(div,eq[l]);
            }
            if(!div){
                if(i!=j && eq[0]==0) return;
                if(eq[0]==denom) { if(excluded[id]) return; known|=bit; }
            } else if(!excluded[id]){
                eq[0]-=denom;
                if(eq[0]%div==0) {
                    // Zero unused coordinates before copying the vector.
                    std::fill(eq.begin()+d,eq.end(),0);
                    options[used++]={eq,id}; possible|=bit;
                }
            }
        }
        if(std::popcount(known)>=target) throw std::runtime_error("unresolved row pattern");
        if(!enough(known,possible)) return;
        std::array<Mask,151> suffix; suffix[used]=0;
        for(int o=used-1;o>=0;o--) suffix[o]=suffix[o+1]|rows[options[o].row].pair;
        auto rejected=excluded;
        for(int o=0;o<used;o++){
            if(!enough(known,suffix[o])) break;
            auto &choice=options[o];
            if(known&rows[choice.row].pair) continue;
            const auto &eq=choice.eq;
            int pivot=1; while(!eq[pivot]) pivot++;
            I c=eq[pivot], sign=c>0?1:-1;
            I nd=narrow((__int128)std::abs(c)*denom), div=nd;
            Model u{};
            for(int i=0;i<m;i++) for(int j=0,t=0;j<d;j++) if(j!=pivot){
                I v=narrow(sign*((__int128)c*a[i][j]-(__int128)a[i][pivot]*eq[j]));
                u[i][t++]=v; div=std::gcd(div,v);
            }
            for(int i=0;i<m;i++) for(int j=0;j<d-1;j++) u[i][j]/=div;
            visit(u,d-1,nd/div,rejected);
            rejected[choice.row]=true;
        }
    }
    void run(){
        Model a{};
        for(int i=1;i<m;i++) a[i][i]=1;
        visit(a,m,1,{});
    }
};
int main(int argc,char **argv){
    int last=argc>1?std::atoi(argv[1]):8, first=argc>2?std::atoi(argv[2]):2;
    if(last>9 || first<2 || first>last) return 2;
    std::vector<std::vector<int>> seeds{{},{},{0,1},{0,1,3},{0,1,3,4},{0,1,3,4,9},
        {0,4,6,7,9,13},{0,4,6,7,9,13,15},{0,4,6,7,9,13,15,27},{0,4,6,7,9,13,15,16,27}};
    for(int m=first;m<=last;m++){
        auto &s=seeds[m]; int edges=0;
        for(int i=0;i<m;i++) for(int j=i+1;j<m;j++){
            int sum=s[i]+s[j];
            if(std::binary_search(s.begin(),s.end(),sum/2)){
                if(!(sum%2)) throw std::runtime_error("seed is not a cap");
                edges++;
            }
        }
        Search search(m,edges+1); search.run();
        std::cout<<"m="<<m<<"  W="<<edges<<"  above excluded; nodes="<<search.nodes<<"  witness:";
        for(int v:s) std::cout<<" "<<v;
        std::cout<<std::endl;
    }
}
