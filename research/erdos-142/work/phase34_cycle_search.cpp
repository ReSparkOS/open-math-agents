// Exhaust two-state deterministic partial digit automata (least significant first).
// Accept if the terminal state is 0. A breadth-first proof tests ALL word lengths.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <vector>

struct Node {int x,y,z,carry,different;};
struct Triple {int a,b,c,out;};
long long root_floor(long long n) {
    auto r=static_cast<long long>(std::sqrt(static_cast<double>(n)));
    while((r+1)*(r+1)<=n) ++r;
    while(r*r>n) --r;
    return r;
}
int main(int argc,char** argv) {
    const int B=argc>1 ? std::atoi(argv[1]) : 5;
    if(B<2 || B>6) return 1;
    std::array<std::vector<Triple>,3> rows;
    for(int carry=-1;carry<=1;++carry)
        for(int a=0;a<B;++a) for(int b=0;b<B;++b) {
            int c=((2*b-a-carry)%B+B)%B;
            rows[carry+1].push_back({a,b,c,(a+c-2*b+carry)/B});
        }
    std::vector<int> edges(2*B);
    unsigned long long all=1;
    for(int i=0;i<2*B;++i) all*=3;
    const long long scale=65536;
    long long best=-1;
    std::vector<int> witness;
    int winner[4]={}, irreducible=0,cap=0,ties=0,periodic_product=0;
    int top_trace=0,top_disc=0;
    for(unsigned long long raw=0;raw<all;++raw) {
        auto code=raw;
        int counts[2][2]={};
        for(int i=0;i<2*B;++i) {
            edges[i]=int(code%3)-1;
            code/=3;
            if(edges[i]>=0) ++counts[i/B][edges[i]];
        }
        if(!counts[0][1] || !counts[1][0]) continue;
        ++irreducible;
        bool seen[48]={};
        auto id=[](Node t){return ((((2*t.x+t.y)*2+t.z)*3+t.carry+1)*2+t.different);};
        std::array<Node,48> queue{};
        Node start{0,0,0,0,0};
        seen[id(start)]=true; queue[0]=start;
        bool bad=false; int end=1;
        for(int i=0;i<end && !bad;++i) {
            const auto s=queue[i];
            for(auto r:rows[s.carry+1]) {
                int x=edges[s.x*B+r.a], y=edges[s.y*B+r.b], z=edges[s.z*B+r.c];
                if(x<0 || y<0 || z<0) continue;
                Node t{x,y,z,r.out,s.different || r.a!=r.c};
                if(t.x==0 && t.y==0 && t.z==0 && !t.carry && t.different) {bad=true;break;}
                if(!seen[id(t)]) {seen[id(t)]=true;queue[end++]=t;}
            }
        }
        if(bad) continue;
        ++cap;
        int a=counts[0][0],b=counts[0][1],c=counts[1][0],d=counts[1][1];
        int trace=a+d, disc=(a-d)*(a-d)+4*b*c;
        if(!a && !d) periodic_product=std::max(periodic_product,b*c);
        auto lower=scale*trace+root_floor(scale*scale*disc);
        if(lower>best) {
            best=lower; top_trace=trace;top_disc=disc;
            witness=edges;winner[0]=a;winner[1]=b;winner[2]=c;winner[3]=d;ties=0;
        }
        if(lower==best) {
            auto v=root_floor(disc), w=root_floor(top_disc);
            bool exact=(trace==top_trace && disc==top_disc) ||
                       (v*v==disc && w*w==top_disc && trace+v==top_trace+w);
            if(!exact) {std::cerr<<"Need finer root isolation\n";std::exit(2);}
            ++ties;
        }
    }
    std::cout<<"radix "<<B<<" irreducible "<<irreducible<<" cap "<<cap
             <<" maximum ("<<top_trace<<"+sqrt("<<top_disc<<"))/2 ties "<<ties
             <<" periodic maximum sqrt("<<periodic_product<<") matrix";
    for(int x:winner) std::cout<<" "<<x;
    std::cout<<" transitions"; for(int e:witness) std::cout<<" "<<e;
    std::cout<<"\n";
}
