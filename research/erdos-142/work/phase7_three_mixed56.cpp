// Explore size (19,19,18) with the global highest site in the first 19-layer.
#define main three_57_original_main
#include "phase7_three_layers.cpp"
#undef main
#include "phase7_fixed_allowed.hpp"
#include <chrono>
struct Partner{M b,bhigh,d,dhigh,holes;};
struct Node{int site,left,right;};
struct Decision {
    std::vector<Node> nodes={{-1,0,0},{-1,1,1}};
    std::unordered_map<M,int> intern;
    std::array<M,49> allowed;
    std::vector<M> reach;
    const Partner* partner=nullptr;
    std::uint64_t tests=0;
    int root=0;
    int build(int a,int b,int i){
        if(a==b)return 0;
        if(i<0)return 1;
        auto begin=highZero.begin();
        int m=std::partition_point(begin+a,begin+b,[i](M x){return !(x&bit(i));})-begin;
        int left=build(a,m,i-1),right=build(m,b,i-1);
        if(!right)return left;
        M hash=(M(i)<<52)|(M(left)<<26)|M(right);
        auto it=intern.find(hash);
        if(it!=intern.end())return it->second;
        int k=nodes.size();
        if(k>=1<<26)std::abort();
        intern.emplace(hash,k);
        nodes.push_back({i,left,right});
        return k;
    }
    Decision(){
        root=build(0,highZero.size(),48);
        reach.resize(nodes.size());
        reach[0]=0;reach[1]=FULL;
        intern.clear();
        std::cout<<"Decision nodes "<<nodes.size()<<std::endl;
    }
    bool visit(int node,M shifts,M a){
        if(!shifts)return false;
        if(node==1){
            for(M h=partner->bhigh;h;h&=h-1)
                for(M q=shifts;q;q&=q-1){
                    int t=times(plus(first(q),first(h),-2),5);
                    M b=shift(partner->b,t),c=shift(minusM(partner->d),times(t,-1));
                    ++tests;
                    if(feasible({a,b,c})){
                        std::cout<<"FEASIBLE 56 "<<a<<' '<<b<<' '<<c<<std::endl;
                        return true;
                    }
                }
            return false;
        }
        const Node& n=nodes[node];
        return visit(n.left,shifts&reach[n.left],a)||
               visit(n.right,shifts&reach[n.right]&allowed[n.site],a|bit(n.site));
    }
    bool run(const Partner& p){
        partner=&p;
        M neg=minusM(p.d);
        for(int k=0;k<49;++k)allowed[k]=(p.holes&bit(k))?FULL:(FULL^shift(neg,k));
        for(int k=2;k<(int)nodes.size();++k){
            const Node& n=nodes[k];
            reach[k]=reach[n.left]|(reach[n.right]&allowed[n.site]);
        }
        return visit(root,reach[root],0);
    }
};
bool deficient_second(const std::vector<Partner>& pool){
    std::uint64_t tests=0;
    M last=0;
    std::array<std::vector<M>,49> pass;
    for(const auto& p:pool){
        if(p.holes!=1)std::abort();
        if(last!=p.b){
            for(int v=0;v<49;++v){
                M forbidden=shift(minusM(p.b),v)&~bit(0);
                pass[v].clear();
                for(M a:highZero)if(!(forbidden&a))pass[v].push_back(a);
            }
            last=p.b;
        }
        for(M h=p.dhigh;h;h&=h-1)for(int t=0;t<49;++t){
            int v=times(plus(times(first(h),2),t,3),-1);
            M B=shift(p.b,t),C=shift(minusM(p.d),times(t,-1));
            for(M a:pass[v]){
                ++tests;
                if(feasible({a,B,C})){
                    std::cout<<"FEASIBLE 56 "<<a<<' '<<B<<' '<<C<<std::endl;
                    return true;
                }
            }
        }
    }
    std::cout<<"Deficient second candidate checks "<<tests<<"; no witness"<<std::endl;
    return false;
}
#ifndef PHASE7_MIXED56_LIBRARY
int main(int argc,char**argv){
    if(argc<2)return 2;
    std::ifstream in(argv[1]);
    Config r;
    while(in>>r.set>>r.high)reps.push_back(r);
    if(reps.size()!=89)return 3;
    catalog();
    fixed7::Enumerator e;
    std::array<std::uint64_t,50> hist{};
    std::vector<Partner> pool;
    int ri=0;
    if(argc>=4 && std::string(argv[2])=="--read"){
        std::ifstream input(argv[3]);
        Partner p;
        while(input>>p.b>>p.bhigh>>p.d>>p.dhigh>>p.holes)pool.push_back(p);
        if(pool.size()!=84268)return 6;
        for(auto p:pool)++hist[pc(p.holes)];
    } else for(auto b:reps){
        auto ds=e.search(FULL^b.set,false,18);
        for(M d:ds){
            M dhigh=0,holes=0;
            for(M x=d;x;x&=x-1)if(e.exposed(first(x),d))dhigh|=bit(first(x));
            for(int a=0;a<49;++a)if(!(b.set&shift(d,times(a,2))))holes|=bit(a);
            ++hist[pc(holes)];pool.push_back({b.set,b.high,d,dhigh,holes});
        }
        ++ri;
        if(ri%10==0)std::cout<<"through "<<ri<<" reps "<<pool.size()<<" partners"<<std::endl;
    }
    std::cout<<"Partner count "<<pool.size()<<"  H sizes";
    for(int i=0;i<50;++i)if(hist[i])std::cout<<' '<<i<<':'<<hist[i];
    std::cout<<std::endl;
    if(argc>=4 && std::string(argv[2])=="--cache"){
        std::ofstream output(argv[3]);
        for(auto p:pool)output<<p.b<<' '<<p.bhigh<<' '<<p.d<<' '<<p.dhigh<<' '<<p.holes<<'\n';
    }
    if(deficient_second(pool))return 0;
    Decision search;
    int limit=argc>4?std::stoi(argv[4]):pool.size();
    auto start=std::chrono::steady_clock::now();
    for(int i=0;i<limit;++i){
        if(search.run(pool.at(i)))return 0;
        if((i+1)%1000==0)
            std::cout<<"Large second "<<i+1<<" partners, "<<search.tests
                     <<" full tests, seconds "<<std::chrono::duration<double>(
                         std::chrono::steady_clock::now()-start).count()<<std::endl;
    }
    std::cout<<"Large second finished "<<limit<<" of "<<pool.size()<<" partners, checks "<<search.tests<<std::endl;
}
#endif
