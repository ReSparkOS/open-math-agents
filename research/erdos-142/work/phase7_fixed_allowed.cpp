// g++ -std=c++17 -O3 -march=native work/phase7_fixed_allowed.cpp -o /tmp/f7
// /tmp/f7                 benchmark published first sets and check small cases
// /tmp/f7 U [--masks]     enumerate the fixed allowed mask U (decimal)
#include "phase7_fixed_allowed.hpp"
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <string>
using fixed7::Mask;
int main(int argc,char** argv){
    fixed7::Enumerator enumerator;
    std::vector<Mask> cases;
    if(argc>1)cases.push_back(std::stoull(argv[1]));
    else{
        for(Mask first:{369458623539343ULL,193009956165376ULL})
            cases.push_back(fixed7::FULL^first);
        Mask published=0;
        for(int p:{0,1,7,9,10,12,15,17,19,20,28,29,33,34,35,38,40,43,45})
            published|=fixed7::bit(p);
        cases.push_back(fixed7::FULL^published);
        // Two small masks containing known solutions: exhaustively compare
        // all size-19 submasks to the two-top enumeration.
        for(Mask base:{369458623539343ULL,193009956165376ULL}){
            Mask u=base,v=fixed7::FULL^u;
            for(int i=0;i<4;++i){u|=v&-v;v&=v-1;}
            const auto exact=enumerator.search(u);
            std::unordered_set<Mask> brute;
            for(Mask omit=u;omit;omit=(omit-1)&u){
                if(fixed7::count(omit)!=4)continue;
                Mask s=u^omit;
                if(enumerator.peels(s))brute.insert(s);
            }
            if(brute!=exact)return 2;
            std::cout<<"small audit "<<u<<" solutions "<<exact.size()<<'\n';
        }
        // These give representative 31-site allowed masks.
        cases.push_back(cases[0]|1);
        cases.push_back(cases[1]|256);
    }
    for(Mask u:cases){
        if(u&~fixed7::FULL){std::cerr<<"mask uses a bit beyond index 48\n";return 1;}
        auto start=std::chrono::steady_clock::now();
        const auto& out=enumerator.search(u);
        std::chrono::duration<double> duration=std::chrono::steady_clock::now()-start;
        std::vector<Mask> sorted(out.begin(),out.end());
        std::sort(sorted.begin(),sorted.end());
        for(Mask s:sorted)if((s&~u)||fixed7::count(s)!=19||!enumerator.peels(s))return 3;
        std::cout<<"U "<<u<<" size "<<fixed7::count(u)<<" solutions "<<out.size()
                 <<" TwoTop "<<enumerator.pair_tests<<" leaves "<<enumerator.leaves
                 <<" seconds "<<duration.count()<<std::endl;
        if(argc>2 && std::string(argv[2])=="--masks")
            for(Mask s:sorted)std::cout<<s<<'\n';
    }
}
