// Exhaustive partial maps from F_3^3 with exactly two colors on every retained line.
// Compile with c++ -O3 -std=c++17. Arguments are number of holes and color limit.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Mask = std::uint32_t;
constexpr int n = 27;
constexpr Mask universe = (Mask(1) << n) - 1;

int id(int x, int y, int z) { return x + 3*y + 9*z; }
int third(int a, int b) {
    int c = 0;
    for (int scale : {1,3,9}) c += ((6 - a/scale%3 - b/scale%3)%3)*scale;
    return c;
}
struct Map {
    Mask table[3][512]{};
    explicit Map(int op) {
        for (int block=0; block<3; ++block) for (int t=1; t<512; ++t) {
            int a=9*block+__builtin_ctz(static_cast<unsigned>(t));
            int x=a%3, y=a/3%3, z=a/9;
            int b=a;
            if (op==0) b=id((x+1)%3,y,z);
            if (op==1) b=id(y,z,x);
            if (op==2) b=id(y,x,z);
            if (op==3) b=id((x+y)%3,y,z);
            if (op==4) b=id((3-x)%3,y,z);
            table[block][t]=table[block][t&(t-1)] | (Mask(1)<<b);
        }
    }
    Mask operator()(Mask x) const {
        return table[0][x&511] | table[1][(x>>9)&511] | table[2][x>>18];
    }
};

struct Coloring {
    int c;
    std::vector<std::array<int,3>> lines;
    std::array<int,n> degree{};
    std::array<int,n> value{};
    std::uint64_t calls=0;
    explicit Coloring(int c_, Mask occupied) : c(c_) {
        for(int a=0; a<n; ++a) if ((occupied>>a)&1) value[a]=-1;
        for(int a=0; a<n; ++a) for(int b=a+1; b<n; ++b) {
            int z=third(a,b);
            if(z>b && value[a]==-1 && value[b]==-1 && value[z]==-1) {
                lines.push_back({a,b,z});
                ++degree[a]; ++degree[b]; ++degree[z];
            }
        }
    }
    bool search(int used) {
        ++calls;
        std::array<unsigned,n> domains{};
        unsigned palette=(1u<<std::min(c,used+1))-1;
        for(int i=0;i<n;++i) if(value[i]<0) domains[i]=palette;
        for (const auto& line: lines) {
            int a=value[line[0]], b=value[line[1]], z=value[line[2]];
            auto constrain=[&](int i,int j,int k) {
                if(i>=0 && j>=0 && value[k]<0) {
                    if(i==j) domains[k]&=~(1u<<i);
                    else domains[k]&=(1u<<i)|(1u<<j);
                }
            };
            constrain(a,b,line[2]); constrain(a,z,line[1]); constrain(b,z,line[0]);
            if(a>=0&&b>=0&&z>=0 && (int(a==b)+int(a==z)+int(b==z)!=1)) return false;
        }
        int next=-1, best=100, score=-1;
        for(int i=0;i<n;++i) if(value[i]<0) {
            int cnt=__builtin_popcount(domains[i]);
            if(!cnt) return false;
            int weight=degree[i];
            if(cnt<best || (cnt==best && weight>score)) {best=cnt; score=weight; next=i;}
        }
        if(next<0) return true;
        for(unsigned d=domains[next]; d; d&=d-1) {
            value[next]=__builtin_ctz(d);
            if(search(std::max(used,value[next]+1))) return true;
        }
        value[next]=-1;
        return false;
    }
};

int main(int argc,char** argv) {
    if(argc!=3) return 2;
    int holes=std::atoi(argv[1]), colors=std::atoi(argv[2]);
    if(holes<0||holes>=n||colors<1||colors>27) return 2;
    std::vector<Map> maps;
    for(int op=0;op<5;++op) maps.emplace_back(op);
    std::vector<bool> seen(Mask(1)<<n,false);
    std::vector<Mask> orbit;
    int reps=0, feasible=0;
    std::uint64_t count=0, nodes=0;
    for(Mask s=(Mask(1)<<holes)-1;;) {
        if(!seen[s]) {
            ++reps;
            orbit.clear(); orbit.push_back(s); seen[s]=true;
            for(std::size_t j=0;j<orbit.size();++j) for(const Map& map: maps) {
                Mask b=map(orbit[j]);
                if(!seen[b]) {seen[b]=true;orbit.push_back(b);}
            }
            count+=orbit.size();
            Coloring solver(colors,universe^s);
            if(solver.search(0)) {
                if(!feasible) {
                    std::cout<<"first witness ";
                    for(int j=0;j<n;++j) {
                        if((s>>j)&1) std::cout<<"- ";
                        else std::cout<<solver.value[j]<<" ";
                    }
                    std::cout<<"\n";
                }
                ++feasible;
            }
            nodes+=solver.calls;
        }
        if(!holes) break;
        Mask low=s&(-s), high=s+low;
        if(high>universe) break;
        s=high|(((s^high)/low)>>2);
    }
    std::cout<<"holes "<<holes<<" colors "<<colors<<" labeled hole masks "<<count
             <<" orbits "<<reps<<" feasible orbits "<<feasible<<" DFS nodes "<<nodes<<"\n";
}

