// g++ -O3 -std=c++17 work/phase7_seven_intersections.cpp -o seven && ./seven
// Enumerate admissible 19-site masks up to affine equivalence, stopping upon
// finding two disjoint admissible size-19 masks on the seven-torus.
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_set>
#include <vector>
using Mask=std::uint64_t;
constexpr int p=7,n=p*p;
constexpr Mask bit(int i){return Mask(1)<<i;}
int mod(int i){return (i%p+p)%p;}
int pos(int x,int y){return p*mod(x)+mod(y);}
int weight(Mask m){return __builtin_popcountll(m);}
int first(Mask m){return __builtin_ctzll(m);}
std::array<std::array<Mask,24>,n> rows;
std::array<Mask,n> links;
std::vector<Mask> axial;
std::unordered_set<Mask> images;
std::uint64_t tested=0,valid=0,orbits=0;
bool found=false;
bool classify=false;
std::vector<Mask> representatives;
bool has_row(int y,Mask m);

Mask normalized(Mask m){
    // The collection of first/second exposed pairs is affine-invariant.
    // An arbitrary third selected site outside their line completes a frame.
    Mask best=~Mask(0);
    for(Mask A=m;A;A&=A-1){
        int a=first(A);
        if(has_row(a,m))continue;
        for(Mask B=m^bit(a);B;B&=B-1){
            int b=first(B);
            if(has_row(b,m^bit(a)))continue;
            int ux=b/p-a/p,uy=b%p-a%p;
            for(Mask C=m^bit(a)^bit(b);C;C&=C-1){
                int c=first(C),vx=c/p-a/p,vy=c%p-a%p;
                int det=mod(ux*vy-uy*vx);
                if(!det)continue;
                constexpr int inv[]={0,1,4,5,2,3,6};
                Mask value=0;
                for(Mask P=m;P;P&=P-1){
                    int k=first(P),x=k/p-a/p,y=k%p-a%p;
                    value|=bit(pos(inv[det]*(vy*x-vx*y),inv[det]*(ux*y-uy*x)));
                }
                if(value<best)best=value;
            }
        }
    }
    return best;
}

bool has_row(int y,Mask m){
    for(Mask pair:rows[y]) if((m&pair)==pair)return true;
    return false;
}
bool admissible(Mask m){
    while(m){
        Mask next=m;
        for(Mask live=m;live;live&=live-1){
            int i=first(live);
            if(!has_row(i,m)) next^=bit(i);
        }
        if(next==m)return false;
        m=next;
    }
    return true;
}
void record(Mask m){
    if(classify){
        Mask canon=normalized(m);
        if(images.insert(canon).second)representatives.push_back(canon);
        orbits=representatives.size();
        return;
    }
    if(images.count(m))return;
    ++orbits;
    std::vector<int> points;
    for(Mask x=m;x;x&=x-1)points.push_back(first(x));
    for(int a=0;a<p;++a)for(int b=0;b<p;++b)
    for(int c=0;c<p;++c)for(int d=0;d<p;++d)if(mod(a*d-b*c)){
        std::array<int,19> linear;
        for(int k=0;k<19;++k){
            int x=points[k]/p,y=points[k]%p;
            linear[k]=pos(a*x+b*y,c*x+d*y);
        }
        for(int tx=0;tx<p;++tx)for(int ty=0;ty<p;++ty){
            Mask transformed=0;
            for(int z:linear)transformed|=bit(pos(z/p+tx,z%p+ty));
            images.insert(transformed);
        }
    }
    for(Mask other:images)if(!(other&m)){
        if(!admissible(other)||weight(other)!=19){std::abort();}
        std::cout<<"DISJOINT "<<m<<' '<<other<<'\n';
        found=true;return;
    }
}
void choose(Mask avail,Mask chosen,int need){
    if(found)return;
    if(!need){
        for(Mask a:axial){
            ++tested;
            Mask m=a|chosen;
            if(admissible(m)){
                ++valid;
                record(m);
                if(found)return;
            }
        }
        return;
    }
    while(weight(avail)>=need&&!found){
        int x=first(avail);
        avail^=bit(x);
        choose(avail&~links[x],chosen|bit(x),need-1);
    }
}
int main(int argc,char**argv){
    classify=argc==3&&std::string(argv[1])=="--classify";
    for(int y=0;y<n;++y){
        int k=0;
        for(int x=0;x<n;++x){
            int z=pos(2*(y/p)-x/p,2*(y%p)-x%p);
            if(x<z)rows[y][k++]=bit(x)|bit(z);
        }
        if(k!=24)return 1;
    }
    Mask outside=0;
    for(int x=0;x<n;++x){
        if(x%p)outside|=bit(x);
        for(int y:{0,p,1}){
            int z=pos(2*(y/p)-x/p,2*(y%p)-x%p);
            if(z!=x)links[x]|=bit(z);
        }
    }
    for(int size=2;size<=4&&!found;++size){
        axial.clear();
        for(int word=0;word<128;++word)if((word&3)==3&&weight(word)==size){
            Mask a=0;
            for(int i=0;i<p;++i)if(word&(1<<i))a|=bit(p*i);
            if(!has_row(0,a)&&!has_row(p,a^1))axial.push_back(a);
        }
        choose(outside&~bit(1)&~links[1],bit(1),19-size-1);
        std::cout<<"through axial size "<<size<<" checked "<<tested<<" valid "<<valid
                 <<" orbits "<<orbits<<" images "<<images.size()<<std::endl;
    }
    if(classify){
        std::ofstream out(argv[2]);
        for(Mask rep:representatives){
            Mask available=0;
            for(Mask v=rep;v;v&=v-1)if(!has_row(first(v),rep))available|=bit(first(v));
            out<<rep<<' '<<available<<'\n';
        }
        std::cout<<"Wrote "<<orbits<<" full affine orbit representatives\n";
    } else if(!found)std::cout<<"ALL SIZE-19 PAIRS INTERSECT\n";
}
