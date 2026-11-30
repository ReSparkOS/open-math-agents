// Independent finite referee for a short first layer in F7^2 times F3.
// Build: g++ -O3 -std=c++17 -fopenmp work/phase25_short_referee.cpp -o /tmp/short-referee
// Run: OMP_NUM_THREADS=4 /tmp/short-referee work/phase7_seven_opposites.txt
// The sole input is the independently enumerated list of 50 opposite pairs.
// Each short plane is enumerated by binary compatible-set branching, without
// computing paths/cycles or importing any other implementation.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
constexpr Mask all = (Mask{1} << 49) - 1;
Mask bit(int p) { return Mask{1} << p; }
int pop(Mask m) { return __builtin_popcountll(m); }
int first(Mask m) { return __builtin_ctzll(m); }
int mod7(int x) { return (x % 7 + 7) % 7; }
int lin(int k, int x, int l, int y) {
    return 7*mod7(k*(x/7)+l*(y/7)) + mod7(k*(x%7)+l*(y%7));
}
int refl[49][49];  // refl[y][x] is the endpoint paired with x about middle y
Mask shifted(Mask src, int t, int sign) {
    Mask dst=0;
    for (;src;src&=src-1) dst |= bit(lin(sign,first(src),sign,t));
    return dst;
}

bool same_layer_exposed(Mask plane,int y) {
    for (Mask x=plane ^ bit(y);x;x&=x-1)
        if (plane & bit(refl[y][first(x)])) return false;
    return true;
}
bool peel_plane(Mask plane) {
    // Delete one exposed point at a time. Such deletion preserves every
    // ordering witness, since removing a site can only destroy midpoint rows.
    while (plane) {
        Mask rest=plane;
        while (rest && !same_layer_exposed(plane,first(rest))) rest &= rest-1;
        if (!rest) return false;
        plane ^= bit(first(rest));
    }
    return true;
}

struct ShortPlaneSearch {
    int second;
    std::array<Mask,49> conflict;
    std::vector<Mask> found;
    void finish(Mask tail) {
        const Mask short_after_zero=tail|bit(second);
        // Each peelable plane appears once: choose its least exposed site
        // after removing the origin, before considering later removals.
        for (Mask t=tail & (bit(second)-1);t;t&=t-1)
            if (same_layer_exposed(short_after_zero,first(t))) return;
        if (peel_plane(tail)) found.push_back(short_after_zero|1);
    }
    void choose_free(Mask free,Mask selected,int goal) {
        if (!goal) { finish(selected);return; }
        while (pop(free)>=goal) {
            int x=first(free);free ^= bit(x);
            choose_free(free,selected|bit(x),goal-1);
        }
    }
    void search(Mask free,Mask selected,int goal) {
        if (!goal) {finish(selected);return;}
        if (pop(free)<goal) return;
        // A greedy matching is a vertex-disjoint set of conflicts; each
        // forces one omission. Its size is a safe bound even if not optimal.
        int omissions=pop(free)-goal;
        int branch=-1;
        for (Mask rest=free;rest;) {
            int x=first(rest); rest ^= bit(x);
            Mask neighbors=conflict[x] & rest;
            if (!neighbors) continue;
            if (--omissions<0) return;
            if (branch<0) branch=x;
            rest ^= bit(first(neighbors));
        }
        if (branch<0) {choose_free(free,selected,goal);return;}
        Mask without=free ^ bit(branch);
        search(without & ~conflict[branch],selected|bit(branch),goal-1);
        search(without,selected,goal);
    }
    std::vector<Mask> enumerate(Mask domain) {
        for (Mask t=domain & ~Mask{1};t;t&=t-1) {
            second=first(t);
            // After fixing origin and second, no tail pair can have either
            // as midpoint, and the negative of second cannot occur.
            Mask free=domain & ~(Mask{1}|bit(second)|bit(refl[0][second]));
            for (int x=0;x<49;x++)
                conflict[x]=bit(refl[0][x])|bit(refl[second][x]);
            search(free,0,16);
        }
        return std::move(found);
    }
};

bool cross_blocked(Mask one,Mask two,int y) {
    if (pop(one)>pop(two)) return cross_blocked(two,one,y);
    for (;one;one&=one-1) if (two & bit(refl[y][first(one)])) return true;
    return false;
}
bool peel_group(std::array<Mask,3> g) {
    // The only different endpoint tags giving middle i are i+1 and i+2.
    // Test reflected endpoints directly, then delete just one point.
    while (g[0]|g[1]|g[2]) {
        bool progress=false;
        for (int i=0;i<3 && !progress;i++) for (Mask t=g[i];t;t&=t-1) {
            int y=first(t);
            if (same_layer_exposed(g[i],y) && !cross_blocked(g[(i+1)%3],g[(i+2)%3],y)) {
                g[i] ^= bit(y);
                progress=true;
                break;
            }
        }
        if (!progress) return false;
    }
    return true;
}
struct Test {Mask b,c;};
int main(int argc,char** argv) {
    try {
        if (argc!=2) throw std::runtime_error("expected opposite-pair file");
        for (int y=0;y<49;y++) for (int x=0;x<49;x++) refl[y][x]=lin(2,y,-1,x);
        std::ifstream in(argv[1]); if (!in) throw std::runtime_error("input unavailable");
        std::set<std::array<Mask,2>> pairs;
        Mask b,d,h;
        while(in>>b>>d>>h) {
            if (h!=1 || (b&d) || ((b|d)&~all) || pop(b)!=19 || pop(d)!=19 ||
                !peel_plane(b) || !peel_plane(d) || !pairs.insert({b,d}).second)
                throw std::runtime_error("invalid opposite-pair record");
        }
        if (!in.eof() || pairs.size()!=50) throw std::runtime_error("incorrect pair data");
        std::map<Mask,std::vector<Test>> tests;
        unsigned total_steps=0;
        for (auto pair:pairs) for (int t=0;t<49;t++) {
            Mask B=shifted(pair[0],t,1),C=shifted(pair[1],t,-1);
            // Zero is the unique short-layer site without a cross-layer row;
            // removing it cannot make any other short site cross-layer-exposed.
            for (int y=0;y<49;y++)
                if (cross_blocked(B,C,y)!=(y!=0)) throw std::runtime_error("unexpected cross-layer hole");
            for (Mask s=B;s;s&=s-1) {
                int y=first(s);
                if (!same_layer_exposed(B,y)) continue;
                // To expose y after removing zero, exclude every reflected
                // opposite-layer point in the short layer, except zero itself.
                Mask domain=all;
                for (Mask z=C;z;z&=z-1) domain &= ~bit(refl[y][first(z)]);
                tests[domain|1].push_back({B,C}); ++total_steps;
            }
        }
        std::vector<Mask> domains;
        std::vector<std::vector<Test>> contexts;
        for (const auto& x:tests) {domains.push_back(x.first);contexts.push_back(x.second);}
        std::uint64_t masks=0,candidates=0,winners=0;
#pragma omp parallel for schedule(dynamic,1) reduction(+:masks,candidates,winners)
        for (int i=0;i<(int)domains.size();i++) {
            auto short_sets=ShortPlaneSearch{}.enumerate(domains[i]);
            masks+=short_sets.size();
            for (auto ctx:contexts[i]) for (Mask a:short_sets) {
                ++candidates;
                if (peel_group({a,ctx.b,ctx.c})) ++winners;
            }
        }
        std::cout<<"opposite pairs "<<pairs.size()<<" second-removal contexts "<<total_steps
            <<" distinct short domains "<<domains.size()<<" short masks across domains "<<masks
            <<" full candidates with multiplicity "<<candidates<<" admissible "<<winners<<'\n';
        return total_steps==3136 && candidates==794723 && !winners ? 0:1;
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n';return 2;
    }
}

