// Exact three-layer screen on F5^2 x Z/3. Build with g++ -O3 -std=c++17.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Mask = std::uint32_t;
constexpr int side = 5, cells = side * side;
constexpr Mask full = (1u << cells) - 1;
int count(Mask m) { return __builtin_popcount(m); }
int index_of(Mask bit) { return __builtin_ctz(bit); }
Mask bit(int i) { return 1u << i; }
int position(int x, int y) { return side*((x%side+side)%side)+(y%side+side)%side; }
int plus(int x, int y, int k=1) { return position(x/side+k*(y/side),x%side+k*(y%side)); }
int times(int x, int k) { return plus(0,x,k); }
Mask reflect[25][5][32], invert[25][5][32];

Mask apply(const Mask table[5][32], Mask s) {
    Mask result=0;
    for (int r=0;r<side;++r) { result|=table[r][s&31]; s>>=5; }
    return result;
}
Mask translate(Mask s,int t) { return apply(invert[t],s); }
Mask negative(Mask s) { return apply(reflect[0],s); }
Mask exposed(Mask s) {
    Mask result=0;
    for (Mask z=s;z;z&=z-1) {
        int y=index_of(z);
        if ((s&apply(reflect[y],s))==bit(y)) result|=bit(y);
    }
    return result;
}
bool feasible(std::array<Mask,3> s) {
    while (s[0]|s[1]|s[2]) {
        auto next=s;
        for (int g=0;g<3;++g) {
            for (Mask z=exposed(s[g]);z;z&=z-1) {
                int y=index_of(z);
                if (!(s[(g+1)%3]&apply(reflect[y],s[(g+2)%3]))) next[g]^=bit(y);
            }
        }
        if (s==next) return false;
        s=next;
    }
    return true;
}
struct Catalogue {std::vector<Mask> all,high,reps;};
Catalogue catalogue(int size) {
    Catalogue cat;
    std::vector<bool> seen(full+1);
    std::vector<std::array<int,25>> linear;
    for (int a=0;a<5;++a) for (int b=0;b<5;++b)
        for (int c=0;c<5;++c) for (int d=0;d<5;++d) if ((a*d-b*c)%5) {
            std::array<int,25> p{};
            for (int i=0;i<25;++i) p[i]=position(a*(i/5)+b*(i%5),c*(i/5)+d*(i%5));
            linear.push_back(p);
        }
    std::vector<int> axes;
    for (int i=1;i<25;++i) if (i<times(i,-1)) axes.push_back(i);
    // At an exposed origin at most one point in each opposite pair survives.
    auto choose=[&](auto&& rec,int k,Mask s,int need)->void {
        if (!need) {
            if (!seen[s]) {
                if (!feasible({s,0,0})) return;
                cat.reps.push_back(s);
                for (const auto& p:linear) {
                    Mask m=0;
                    for (Mask z=s;z;z&=z-1) m|=bit(p[index_of(z)]);
                    for (int t=0;t<25;++t) {
                        Mask image=translate(m,t);
                        if (!seen[image]) { seen[image]=true; cat.all.push_back(image); }
                    }
                }
            }
            cat.high.push_back(s);
            return;
        }
        for (int j=k;j<=int(axes.size())-need;++j) {
            int i=axes[j];
            rec(rec,j+1,s|bit(i),need-1);
            rec(rec,j+1,s|bit(times(i,-1)),need-1);
        }
    };
    choose(choose,0,1,size-1);
    std::cout<<"layer "<<size<<" representatives "<<cat.reps.size()<<" all "<<cat.all.size()<<" exposed zero "<<cat.high.size()<<std::endl;
    return cat;
}
bool test(const Catalogue& ac,const Catalogue& bc,const Catalogue& cc) {
    std::uint64_t pairs=0,passes=0;
    for (Mask b:bc.reps) for (Mask d:cc.all) if (!(b&d)) {
        ++pairs;
        Mask holes=0;
        for (int i=0;i<25;++i) if (!(b&translate(d,times(i,2)))) holes|=bit(i);
        for (Mask h=exposed(b);h;h&=h-1) for (int t=0;t<25;++t) {
            Mask forbidden=translate(d,plus(times(index_of(h),2),t,3))&~holes;
            for (Mask a:ac.high) if (!(a&forbidden)) {
                ++passes;
                std::array<Mask,3> triple={a,translate(b,t),translate(negative(d),times(t,-1))};
                if (feasible(triple)) {
                    std::cout<<"feasible "<<triple[0]<<" "<<triple[1]<<" "<<triple[2]<<std::endl;
                    return true;
                }
            }
        }
    }
    std::cout<<"exhausted "<<pairs<<" pairs, "<<passes<<" three-layer tests"<<std::endl;
    return false;
}
int main(int argc,char**argv) {
    if (argc!=2) return 2;
    int target=std::atoi(argv[1]);
    if (target<29 || target>30) return 2;
    for (int y=0;y<25;++y) for (int r=0;r<5;++r) for (int w=0;w<32;++w)
        for (int j=0;j<5;++j) if (w&(1<<j)) {
            reflect[y][r][w]|=bit(plus(times(y,2),5*r+j,-1));
            invert[y][r][w]|=bit(plus(y,5*r+j));
        }
    std::array<Catalogue,11> cats;
    for (int s=target-20;s<=10;++s) cats[s]=catalogue(s);
    for (int a=target-20;a<=10;++a) for (int b=target-20;b<=10;++b) {
        int c=target-a-b;
        if (c<target-20||c>10) continue;
        std::cout<<"testing "<<a<<" "<<b<<" "<<c<<std::endl;
        if (test(cats[a],cats[b],cats[c])) return 0;
    }
    std::cout<<"NO SET OF SIZE "<<target<<std::endl;
}
