// g++ -std=c++17 -O3 -march=native work/phase7_seven_catalogue_referee.cpp -o /tmp/f7catalog
// /tmp/f7catalog work/phase7_seven_orbits.txt
//
// Normalize only the first two removed sites. Every affine-geometry orbit
// has an image with them at (0,0), (1,0). Compare the independently listed
// representatives' images with all surviving independent 17-site tails.
#include "phase7_fixed_allowed.hpp"
#include <fstream>
#include <iostream>
#include <stdexcept>

using fixed7::Mask;
using fixed7::bit;
using fixed7::first;

int mod7(int x) { return (x%7+7)%7; }
int point(int x,int y) { return 7*mod7(x)+mod7(y); }
int reflection(int m,int x) { return point(2*(m/7)-x/7,2*(m%7)-x%7); }
void require(bool value,const char *s) { if(!value) throw std::runtime_error(s); }

Mask removable(Mask s) {
    Mask out=0;
    for(Mask mids=s;mids;mids&=mids-1) {
        int m=first(mids);
        bool ok=true;
        for(Mask ends=s^bit(m);ends;ends&=ends-1)
            if(s&bit(reflection(m,first(ends)))) { ok=false; break; }
        if(ok)out|=bit(m);
    }
    return out;
}

void verify_height(Mask original) {
    std::array<long long,49> height{};
    std::vector<Mask> layers;
    for(Mask s=original;s;) {
        Mask drop=removable(s);
        require(drop!=0,"closed midpoint core in an alleged representative");
        layers.push_back(drop);
        s^=drop;
    }
    long long level=1;
    for(auto it=layers.rbegin();it!=layers.rend();++it,level*=3)
        for(Mask t=*it;t;t&=t-1)height[first(t)]=level;
    for(Mask mids=original;mids;mids&=mids-1)
        for(Mask ends=original;ends;ends&=ends-1) {
            int y=first(mids),x=first(ends),z=reflection(y,x);
            if(original&bit(z))
                require(height[x]+height[z]-2*height[y]>=int(x!=z),"bad integer height");
        }
}

// Given an ordered exposed pair, enumerate linear maps taking b-a to e1.
// Translation is then uniquely prescribed by the requirement that a maps to 0.
void normalized_images(Mask s,int a,int b,std::unordered_set<Mask>& images) {
    int dx=b/7-a/7,dy=b%7-a%7;
    for(int u=0;u<7;++u)for(int v=0;v<7;++v) {
        if(mod7(u*dx+v*dy)!=1)continue;
        for(int w=0;w<7;++w)for(int z=0;z<7;++z) {
            if(mod7(w*dx+z*dy)!=0 || mod7(u*z-v*w)==0)continue;
            Mask image=0;
            for(Mask t=s;t;t&=t-1) {
                int k=first(t),x=k/7-a/7,y=k%7-a%7;
                image|=bit(point(u*x+v*y,w*x+z*y));
            }
            images.insert(image);
        }
    }
}

int main(int argc,char** argv) {
    require(argc==2,"supply the orbit catalogue path");
    std::ifstream in(argv[1]);
    require(in.good(),"cannot open orbit catalogue");
    std::unordered_set<Mask> classified;
    int orbits=0;
    int rejected_extensions=0;
    std::uint64_t labeled=0;
    Mask s,tops;
    while(in>>s>>tops) {
        require(!(s&~fixed7::FULL) && fixed7::count(s)==19 && tops==removable(s),"bad input row");
        verify_height(s);
        for(Mask extra=fixed7::FULL^s;extra;extra&=extra-1) {
            Mask tail=s|bit(first(extra));
            while(Mask drop=removable(tail))tail^=drop;
            require(tail!=0,"an admissible size-20 extension exists");
            ++rejected_extensions;
        }
        std::unordered_set<Mask> images;
        int pair_count=0;
        for(Mask f=tops;f;f&=f-1) {
            int a=first(f);
            for(Mask v=removable(s^bit(a));v;v&=v-1) {
                normalized_images(s,a,first(v),images);
                ++pair_count;
            }
        }
        // There are 42 possible invertible linear maps for each chosen pair.
        require(!images.empty() && (42*pair_count)%images.size()==0,"stabilizer");
        auto stabilizer=(42*pair_count)/images.size();
        constexpr std::uint64_t affine_group_size=49ULL*48*42;
        require(affine_group_size%stabilizer==0,"orbit size");
        labeled+=affine_group_size/stabilizer;
        for(Mask m:images)require(classified.insert(m).second,"two representatives share an orbit");
        ++orbits;
    }
    require(in.eof() && orbits==89,"unexpected table size");
    fixed7::Enumerator e;
    e.search_tops(fixed7::FULL,0,7);
    // After excluding the first two sites and reflection of the second
    // through the first, their reflection matchings induce P4 and three
    // cycles C14. The independent-set polynomial coefficient of degree 17
    // in I(P4) * I(C14)^3 is 117265386.
    require(e.leaves==117265386,"independent-tail count");
    require(e.result==classified,"normalized mask sets differ");
    std::cout<<"PASS: "<<orbits<<" affine orbits, "<<e.leaves
             <<" independent tails, "<<classified.size()<<" admissible normalized masks, "
             <<labeled<<" distinct labeled size-19 masks, "
             <<rejected_extensions<<" rejected representative extensions to size 20\n";
}
