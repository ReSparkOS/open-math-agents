// Exact near-capacity search over the three opposite pairs of side-six layers.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using Mask = std::uint64_t;
using Pair = std::array<Mask,2>;
using Choices = std::vector<Pair>;
using Layer = std::array<unsigned,9>;
using Labels = std::array<unsigned,27>;
struct State { Pair mask; std::array<Layer,2> parity; };

static std::array<std::array<std::pair<int,int>,13>,27> opposite;
static std::vector<std::vector<State>> states;
static std::array<std::vector<Pair>,9> groups;
static std::array<int,9> caps;
static std::uint64_t tested;
static std::array<Pair,3> witness;

static int count(Mask m) { return __builtin_popcountll(m); }

static void choose_groups(int group,int loss,Pair pair) {
    if(group==9) {
        std::array<Layer,2> parity{};
        for(int side=0;side<2;++side)
            for(int p=0;p<36;++p) if((pair[side]>>p)&1) {
                const int x=p/6,y=p%6;
                for(int tag=0;tag<2;++tag)
                    parity[tag][(x%3)*3+y%3] |= 1u<<((x%2)*4+(y%2)*2+(tag^side));
            }
        states[loss].push_back({pair,parity});
        return;
    }
    for(auto part:groups[group]) {
        const int next=loss+caps[group]-count(part[0])-count(part[1]);
        if(next<int(states.size()))
            choose_groups(group+1,next,{pair[0]|part[0],pair[1]|part[1]});
    }
}

static bool peel(Labels label) {
    unsigned live=0;
    for(int j=0;j<27;++j) if(label[j]) live |= 1u<<j;
    while(live) {
        unsigned before=live;
        for(unsigned left=live;left;left&=left-1) {
            const int j=__builtin_ctz(left);
            bool blocked=false;
            for(auto [a,b]:opposite[j]) if(label[a]&label[b]) { blocked=true; break; }
            if(!blocked) { label[j]=0;live&=~(1u<<j); }
        }
        if(live==before) return false;
    }
    return true;
}

static bool search(int loss) {
    for(int i=0;i<=loss;++i) for(int j=0;j<=loss-i;++j) {
        const int k=loss-i-j;
        for(const State &a:states[i]) for(const State &b:states[j]) {
            Labels labels{};
            for(int p=0;p<9;++p) {
                labels[p*3]=a.parity[0][p];
                labels[p*3+1]=b.parity[1][p];
            }
            for(const State &c:states[k]) {
                for(int p=0;p<9;++p) labels[p*3+2]=c.parity[0][p];
                ++tested;
                if(peel(labels)) {witness={a.mask,b.mask,c.mask};return true;}
            }
        }
    }
    return false;
}

int main(int argc,char**argv) {
    if(argc!=4) {std::cerr<<"usage: six_ranks LOWER_MASK UPPER_MASK MAX_LOSS\n";return 1;}
    Pair offered={std::stoull(argv[1]),std::stoull(argv[2])};
    const int maxloss=std::stoi(argv[3]);
    if(maxloss<0 || maxloss>9 || (offered[0]>>36) || (offered[1]>>36)) return 1;
    states.resize(maxloss+1);
    int total=0;
    for(int p=0;p<9;++p) {
        Mask fibre=0;
        for(int a:{0,3}) for(int b:{0,3}) fibre|=Mask(1)<<(6*(p/3+a)+p%3+b);
        groups[p].push_back({0,0});
        for(int s=0;s<2;++s) {
            const Mask m=offered[s]&fibre;
            caps[p]=std::max(caps[p],count(m));
            for(Mask u=m;u;u=(u-1)&m) {
                Pair single{};single[s]=u;groups[p].push_back(single);
            }
        }
        total+=3*caps[p];
    }
    choose_groups(0,0,{0,0});
    for(int j=0;j<27;++j) {
        int n=0;
        for(int a=0;a<27;++a) {
            int b=0;
            for(int place:{9,3,1}) b+=((2*(j/place%3)-(a/place%3)+3)%3)*place;
            if(a<b) opposite[j][n++]={a,b};
        }
        if(n!=13) return 2;
    }
    for(int loss=0;loss<=maxloss;++loss) {
        tested=0;
        const bool found=search(loss);
        std::cout<<"size "<<total-loss<<" checked "<<tested<<" feasible "<<found<<std::endl;
        if(found) {
            for(const auto &p:witness) std::cout<<p[0]<<" "<<p[1]<<std::endl;
            return 0;
        }
    }
    return 0;
}
