// Per-instance cross-check of the mixed-layer decision structure against a
// literal scan of every first-layer mask. No rank tests on unrelated partners.
// Compile with g++ -std=c++17 -O3 -march=native. Arguments: the 89-orbit list
// and the previously certified file of 50 disjoint 19/19 pairs.
#define PHASE7_MIXED56_LIBRARY
#include "phase7_three_mixed56.cpp"
int lin(int a,int k,int b,int l){
    int x=(k*(a/7)+l*(b/7))%7,y=(k*(a%7)+l*(b%7))%7;
    return 7*((x+7)%7)+(y+7)%7;
}
M actual(M s,int k,int x,int l){
    M out=0;
    for(;s;s&=s-1)out|=bit(lin(first(s),k,x,l));
    return out;
}
M exposed_direct(M s){
    M out=s;
    for(M p=s;p;p&=p-1)for(M r=p&(p-1);r;r&=r-1)
        out&=~bit(lin(first(p),4,first(r),4));
    return out;
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    std::ifstream orbits(argv[1]),pairs_file(argv[2]);
    Config c;
    while(orbits>>c.set>>c.high)reps.push_back(c);
    if(reps.size()!=89)return 3;
    catalog();
    std::vector<Partner> pool;
    M b,d,holes;
    for(int idx=0;pairs_file>>b>>d>>holes;idx++){
        if(idx==0||idx==24||idx==49){
            d&=d-1;
            M cross=0;
            for(M u=b;u;u&=u-1)for(M v=d;v;v&=v-1)
                cross|=bit(lin(first(u),4,first(v),-4));
            if((cross^FULL)!=1 || (d&b))return 4;
            pool.push_back({b,exposed_direct(b),d,exposed_direct(d),1});
        }
    }
    if(pool.size()!=3)return 5;
    Decision dd;
    for(const Partner& p:pool){
        std::uint64_t big=0,small=0;
        for(int t=0;t<49;t++){
            M B=actual(p.b,1,t,1),C=actual(p.d,-1,t,-1);
            for(int branch=0;branch<2;branch++){
                M middle_layer=branch==0?B:C,opposite=branch==0?C:B;
                for(M y=exposed_direct(middle_layer);y;y&=y-1){
                    int second=first(y);
                    M forbid=0;
                    for(M v=opposite;v;v&=v-1)forbid|=bit(lin(second,2,first(v),-1));
                    forbid&=~bit(0);
                    std::uint64_t count=0;
                    for(M a:highZero)count+=!(forbid&a);
                    if(branch==0)big+=count;
                    else small+=count;
                    int orient=branch==0?1:-1;
                    int original=lin(second,orient,t,-1);
                    int phase=lin(original,2,t,3);
                    if(branch==0){
                        if(t!=lin(phase,5,original,-10))return 6;
                        if(forbid!=(actual(p.d,1,phase,1)&~bit(0)))return 7;
                    }else if(forbid!=(actual(p.b,-1,phase,-1)&~bit(0)))return 8;
                }
            }
        }
        auto before=dd.tests;
        if(dd.run(p))return 9;
        if(dd.tests-before!=big)return 10;
        std::cout<<"B "<<p.b<<" D "<<p.d<<" direct counts large "<<big
                 <<" deficient "<<small<<"; large decision matches\n";
    }
}
