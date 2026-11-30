// Regenerate the 18-point partners for the 56-point exclusion. Input contains
// only the verified 19-point representatives. No previous partner file is read.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using Mask = std::uint64_t;
constexpr Mask full = (Mask(1)<<49)-1;
int count(Mask m) {return __builtin_popcountll(m);}
int first(Mask m) {return __builtin_ctzll(m);}
Mask bit(int x) {return Mask(1)<<x;}
int reflect(int center,int x) {
    int a=(2*(center/7)-x/7+7)%7, b=(2*(center%7)-x%7+7)%7;
    return 7*a+b;
}

struct Referee {
    Mask mirror[49][7][128]{};
    std::array<Mask,49> edge{};
    std::unordered_set<Mask> good;
    Mask initial=0;
    int target=0;

    Referee() {
        for(int p=0;p<49;++p) for(int row=0;row<7;++row)
            for(int s=1;s<128;++s)
                mirror[p][row][s]=mirror[p][row][s&(s-1)]|bit(reflect(p,7*row+first(s)));
    }

    bool exposed(int p,Mask s) const {
        Mask other=s&~bit(p), digits=other;
        for(int row=0;digits;++row,digits>>=7)
            if(other&mirror[p][row][digits&127]) return false;
        return true;
    }

    bool peelable(Mask s) const {
        while(s) {
            Mask points=s;
            while(points && !exposed(first(points),s)) points&=points-1;
            if(!points) return false;
            s &= ~bit(first(points));
        }
        return true;
    }
    Mask exposed_set(Mask s) const {
        Mask result=0;
        for(Mask xs=s;xs;xs&=xs-1)
            if(exposed(first(xs),s)) result|=bit(first(xs));
        return result;
    }

    // The two initially selected exposed points are valid deletions for every
    // completion. The remaining set can be tested without either point.
    void emit(Mask chosen) {
        if(peelable(chosen)) good.insert(initial|chosen);
    }
    void combinations(Mask available,Mask chosen,int need) {
        if(!need) {emit(chosen);return;}
        int n=count(available);
        if(n==need) {emit(chosen|available);return;}
        for(;n>=need;available&=available-1,--n) {
            Mask x=available&-available;
            combinations(available&~(x|(x-1)),chosen|x,need-1);
        }
    }
    void independent(Mask available,Mask chosen,int need) {
        const int size=count(available);
        if(size<need) return;
        if(!need) {emit(chosen);return;}
        // Greedy matching certifies an upper bound on remaining independent sites.
        Mask pending=available;
        int matching=0, pivot=-1, degree=0;
        while(pending) {
            int x=first(pending);
            pending&=~bit(x);
            Mask adjacent=edge[x]&available;
            int deg=count(adjacent);
            if(deg>degree) {degree=deg;pivot=x;}
            Mask pair=adjacent&pending;
            if(pair) {
                pending&=~bit(first(pair));
                if(++matching>size-need) return;
            }
        }
        if(!degree) {combinations(available,chosen,need);return;}
        // The two branches partition all completions by membership of pivot.
        Mask x=bit(pivot), rest=available&~x;
        independent(rest&~edge[pivot],chosen|x,need-1);
        independent(rest,chosen,need);
    }

    void run(Mask domain,int k) {
        good.clear(); target=k;
        for(Mask ps=domain;ps;ps&=ps-1) {
            int p=first(ps);
            for(Mask qs=domain&~bit(p);qs;qs&=qs-1) {
                int q=first(qs);
                initial=bit(p)|bit(q);
                Mask available=domain&~initial&~bit(reflect(p,q));
                for(Mask xs=available;xs;xs&=xs-1) {
                    int x=first(xs);
                    edge[x]=available&(bit(reflect(p,x))|bit(reflect(q,x)));
                }
                independent(available,0,target-2);
            }
        }
    }
};

int main(int argc,char**argv) {
    if(argc<3 || argc>4) {std::cerr<<"usage: partner_referee orbits.txt output.tsv [limit]\n";return 2;}
    Referee test;
    for(Mask small:{Mask(0x192d4f73),Mask(0x73c4aa5)}) {
        std::unordered_set<Mask> expected;
        for(Mask s=small;s;s=(s-1)&small) if(count(s)==8 && test.peelable(s)) expected.insert(s);
        test.run(small,8);
        if(test.good!=expected) throw std::runtime_error("direct subset check failed");
    }
    std::ifstream in(argv[1]);
    std::ofstream output(argv[2]);
    if(!in||!output) throw std::runtime_error("file open failed");
    Mask rep,unused;
    int n=0,limit=argc==4?std::stoi(argv[3]):89;
    std::size_t total=0;
    while(n<limit && in>>rep>>unused) {
        if(count(rep)!=19 || !test.peelable(rep)) throw std::runtime_error("invalid input representative");
        test.run(full^rep,18);
        std::vector<Mask> partners(test.good.begin(),test.good.end());
        std::sort(partners.begin(),partners.end());
        Mask rep_exposed=test.exposed_set(rep);
        for(Mask s:partners) {
            Mask holes=full;
            for(Mask bs=rep;bs;bs&=bs-1) for(Mask ds=s;ds;ds&=ds-1) {
                int b=first(bs), d=first(ds);
                int x=4*(b/7-d/7+7)%7, y=4*(b%7-d%7+7)%7;
                holes&=~bit(7*x+y);
            }
            if(holes!=1) throw std::runtime_error("hole besides the origin");
            output<<rep<<" "<<rep_exposed<<" "<<s<<" "<<test.exposed_set(s)<<" "<<holes<<"\n";
        }
        total+=partners.size();
        ++n;
        if(n==1 || n%5==0 || n==limit) std::cout<<"representatives "<<n<<" distinct pairs "<<total<<"\n"<<std::flush;
    }
    if(n!=limit || (n==89 && total!=84268)) throw std::runtime_error("partner count changed");
}

