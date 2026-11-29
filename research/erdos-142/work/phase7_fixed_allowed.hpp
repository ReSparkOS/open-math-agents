// Enumerate all 19-point height-admissible subsets of a prescribed F7^2 mask.
// Exact: the first two removable points give two matchings whose union has
// maximum degree two. Enumerate independent subsets in its path components.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <stdexcept>
#include <unordered_set>
#include <vector>

namespace fixed7 {
using Mask=std::uint64_t;
constexpr Mask FULL=(Mask(1)<<49)-1;
inline int first(Mask s) { return __builtin_ctzll(s); }
inline int count(Mask s) { return __builtin_popcountll(s); }
inline Mask bit(int p) { return Mask(1)<<p; }
struct Enumerator {
    int reflect[49][49];
    Mask pairs[49][24];
    std::uint64_t pair_tests=0, leaves=0;
    bool first_only=false;
    std::unordered_set<Mask> result;
    Enumerator() {
        for(int y=0;y<49;++y){
            int n=0;
            for(int x=0;x<49;++x){
                int z=7*((2*(y/7)-x/7+14)%7)+(2*(y%7)-x%7+14)%7;
                reflect[y][x]=z;
                if(x<z)pairs[y][n++]=bit(x)|bit(z);
            }
        }
    }
    bool exposed(int p,Mask s) const {
        for(Mask pair:pairs[p]) if((s&pair)==pair)return false;
        return true;
    }
    bool peels(Mask s) const {
        while(s){
            Mask drop=0;
            for(Mask t=s;t;t&=t-1){
                int p=first(t);
                if(exposed(p,s))drop|=bit(p);
            }
            if(!drop)return false;
            s^=drop;
        }
        return true;
    }
    // Graph of the two reflections is swept in path (or cyclic) order.
    // Each component contributes a list of possibilities, indexed by size.
    struct Component {
        std::vector<int> path;
        bool cycle=false;
        int capacity=0;
        std::array<std::vector<Mask>,26> options;
    };
    int need_after_two=17;
    void component_options(Component& c,int i,int size,Mask mask,int minsize,
                           bool previous,bool initial){
        int n=c.path.size();
        if(size+(n-i+1)/2<minsize)return;
        if(i==n){
            if(size>=minsize)c.options[size].push_back(mask);
            return;
        }
        component_options(c,i+1,size,mask,minsize,false,initial);
        if(!previous && !(c.cycle && i==n-1 && initial)){
            component_options(c,i+1,size+1,mask|bit(c.path[i]),minsize,true,initial || i==0);
        }
    }
    void combine(const std::vector<Component>& comps,int i,int need,int cap,Mask s,Mask tops){
        if(first_only && !result.empty())return;
        if(i==int(comps.size())){
            if(need==0){
                ++leaves;
                if(peels(s))result.insert(s|tops);
            }
            return;
        }
        const Component& c=comps[i];
        cap-=c.capacity;
        for(int k=std::max(0,need-cap);k<=std::min(need,c.capacity);++k)
            for(Mask choice:c.options[k])combine(comps,i+1,need-k,cap,s|choice,tops);
    }
    void search_tops(Mask u,int a,int b){
        ++pair_tests;
        Mask tops=bit(a)|bit(b);
        Mask avail=u&~(tops|bit(reflect[a][b]));
        if(count(avail)<need_after_two)return;
        Mask adj[49]{};
        Mask ends=0;
        for(Mask t=avail;t;t&=t-1){
            int x=first(t);
            adj[x]=avail&(bit(reflect[a][x])|bit(reflect[b][x]));
            if(count(adj[x])<=1)ends|=bit(x);
        }
        int cap=0;
        std::vector<Component> comps;
        Mask left=avail;
        while(left){
            bool cycle=!(left&ends);
            int p=first(cycle?left:left&ends);
            comps.emplace_back();
            Component& c=comps.back();
            c.cycle=cycle;
            while(true){
                c.path.push_back(p);
                left^=bit(p);
                Mask nxt=adj[p]&left;
                if(!nxt)break;
                p=first(nxt);
            }
            c.capacity=(int(c.path.size())+!cycle)/2;
            cap+=c.capacity;
        }
        if(cap<need_after_two)return;
        for(auto& c:comps)
            component_options(c,0,0,0,std::max(0,need_after_two-cap+c.capacity),false,false);
        combine(comps,0,need_after_two,cap,0,tops);
    }
    // The returned set belongs to this object and survives until next search.
    const std::unordered_set<Mask>& search(Mask u,bool stop_at_first=false,int target=19){
        if(target<2 || target>49)throw std::invalid_argument("invalid target size");
        result.clear(); pair_tests=leaves=0;
        first_only=stop_at_first;
        need_after_two=target-2;
        if(count(u)<target)return result;
        for(Mask i=u;i;i&=i-1){
            int a=first(i);
            for(Mask j=u^bit(a);j;j&=j-1){
                int b=first(j);
                search_tops(u,a,b);
                if(first_only && !result.empty())return result;
            }
        }
        return result;
    }
    // Enumerate exactly the solutions in which a is present and exposed.
    const std::unordered_set<Mask>& search_with_exposed(Mask u,int a,int target=19){
        if(target<2 || target>49)throw std::invalid_argument("invalid target size");
        result.clear(); pair_tests=leaves=0;
        first_only=false;
        need_after_two=target-2;
        if(!(u&bit(a)) || count(u)<target)return result;
        for(Mask rest=u^bit(a);rest;rest&=rest-1)search_tops(u,a,first(rest));
        return result;
    }
};
} // namespace fixed7
