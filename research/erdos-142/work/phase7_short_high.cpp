// Test a 56-site configuration whose largest height occurs in its 18-site layer.
// Sibling dependency: phase7_fixed_allowed.hpp. Input generated and
// independently checked earlier: phase7_seven_opposites.txt.
// g++ -std=c++17 -O3 -march=native phase7_short_high.cpp -o short-high
// ./short-high phase7_seven_opposites.txt
#include "phase7_fixed_allowed.hpp"
#include <chrono>
#include <fstream>
#include <iostream>
#include <set>
using fixed7::Mask;
using fixed7::bit;
using fixed7::count;
using fixed7::first;
int mid[147][147];
int mod7(int a){return (a%7+7)%7;}
int comb(int p,int k,int z,int l){
    return 7*mod7(k*(p/7)+l*(z/7))+mod7(k*(p%7)+l*(z%7));
}
Mask translate(Mask s,int k,int t,int l){
    Mask out=0;
    for(;s;s&=s-1)out|=bit(comb(first(s),k,t,l));
    return out;
}
bool full_peels(Mask a,Mask b,Mask c){
    int n=0,live[56];
    Mask layers[3]={a,b,c};
    for(int j=0;j<3;j++)for(Mask u=layers[j];u;u&=u-1)live[n++]=49*j+first(u);
    if(n!=56)std::abort();
    while(n){
        bool middle[147]={};
        for(int i=1;i<n;++i)for(int j=0;j<i;++j)middle[mid[live[i]][live[j]]]=true;
        int k=0;
        for(int i=0;i<n;++i)if(middle[live[i]])live[k++]=live[i];
        if(n==k)return false;
        n=k;
    }
    return true;
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    std::ifstream in(argv[1]);
    std::set<std::array<Mask,2>> inputs;
    Mask b,d,h;
    while(in>>b>>d>>h){
        if(h!=1||count(b)!=19||count(d)!=19||(b&d))return 3;
        inputs.insert({b,d});
    }
    if(inputs.size()!=50)return 4;
    for(int i=0;i<147;++i)for(int j=0;j<147;++j)
        mid[i][j]=49*((2*(i/49+j/49))%3)+comb(i%49,4,j%49,4);
    fixed7::Enumerator e;
    std::size_t tested=0,calls=0,winners=0;
    const auto start=std::chrono::steady_clock::now();
    for(auto input:inputs){
        b=input[0];d=input[1];
        // Check the singleton-hole condition without shifts or orbit assumptions.
        Mask bm=0;
        for(Mask x=b;x;x&=x-1)for(Mask z=d;z;z&=z-1)
            bm|=bit(comb(first(x),4,first(z),-4));
        if((bm^fixed7::FULL)!=1)return 5;
        for(Mask s=b;s;s&=s-1){
            int b0=first(s);
            if(!e.exposed(b0,b))continue;
            for(int t=0;t<49;++t){
                Mask second=translate(b,1,t,1),third=translate(d,-1,t,-1);
                int y=comb(b0,1,t,1);
                Mask forbidden=translate(third,-1,y,2);
                Mask allowed=(fixed7::FULL^forbidden)|1;
                ++calls;
                for(Mask a:e.search_with_exposed(allowed,0,18)){
                    ++tested;
                    if(full_peels(a,second,third)){
                        std::cout<<"WITNESS "<<a<<' '<<second<<' '<<third<<std::endl;
                        ++winners;
                    }
                }
            }
        }
    }
    std::chrono::duration<double> elapsed=std::chrono::steady_clock::now()-start;
    std::cout<<"compatible 19-layer pairs "<<inputs.size()<<" anchored searches "<<calls
             <<" complete candidates (with multiplicity) "<<tested<<" admissible "<<winners
             <<" seconds "<<elapsed.count()<<'\n';
}
