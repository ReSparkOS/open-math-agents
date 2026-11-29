// Independently check a claimed complete list of AGL orbits of 19-sets in F7²
// for possible 57-sets in F7² x F3. Never builds a catalogue of affine images.
// g++ -std=c++17 -O3 -march=native work/phase7_three_layers_referee.cpp -o referee
// ./referee work/phase7_seven_orbits.txt
#include "phase7_fixed_allowed.hpp"
#include <chrono>
#include <fstream>
#include <iostream>
#include <set>
using fixed7::Mask;
using fixed7::bit;
using fixed7::first;
using fixed7::count;
int mod7(int a){return (a%7+7)%7;}
int combine_point(int k,int p,int l,int t){
    return 7*mod7(k*(p/7)+l*(t/7))+mod7(k*(p%7)+l*(t%7));
}
std::vector<int> members(Mask s){
    std::vector<int> ans;
    for(;s;s&=s-1)ans.push_back(first(s));
    return ans;
}
Mask transform(Mask s,int k,int l,int t){
    Mask z=0;
    for(;s;s&=s-1)z|=bit(combine_point(k,first(s),l,t));
    return z;
}
// Midpoint-index table computed by actual componentwise group arithmetic;
// inverses of 2 modulo 7 and modulo 3 are 4 and 2, respectively.
int midpoint[147][147];
bool admissible(Mask a,Mask b,Mask c){
    std::vector<int> s;
    for(int k=0;k<3;k++)
        for(int z:members(k==0?a:(k==1?b:c)))s.push_back(k*49+z);
    while(!s.empty()){
        bool covered[147]={};
        for(unsigned i=1;i<s.size();i++)
            for(unsigned j=0;j<i;j++)covered[midpoint[s[i]][s[j]]]=true;
        std::vector<int> nxt;
        for(int z:s)if(covered[z])nxt.push_back(z);
        if(nxt.size()==s.size())return false;
        s.swap(nxt);
    }
    return true;
}
int main(int argc,char**argv){
    if(argc!=2 && argc!=4)return 2;
    for(int p=0;p<147;p++)for(int z=0;z<147;z++){
        int tag=(2*(p/49+z/49))%3;
        midpoint[p][z]=49*tag+combine_point(4,p%49,4,z%49);
    }
    std::ifstream in(argv[1]);
    fixed7::Enumerator partners,anchored;
    std::uint64_t norbit=0,npairs=0,firsttwo=0,passed=0,anchored_calls=0;
    std::set<Mask> first_masks;
    std::set<std::array<Mask,3>> distinct;
    std::set<std::array<Mask,3>> pair_records;
    std::multiset<std::array<Mask,3>> full_records;
    Mask b,printed_high;
    while(in>>b>>printed_high){
        if(count(b)!=19 || !partners.peels(b))return 3;
        ++norbit;
        Mask highs=0;
        for(int x:members(b))if(partners.exposed(x,b))highs|=bit(x);
        if(highs!=printed_high)return 4;
        for(Mask d:partners.search(fixed7::FULL^b)){
            ++npairs;
            // Midpoints of the two differently tagged layers B,-D.
            Mask cross_mid=0;
            for(int u:members(b))for(int v:members(d))cross_mid|=bit(combine_point(4,u,-4,v));
            if((fixed7::FULL^cross_mid)!=1){
                std::cerr<<"failure of unique cross-layer hole\n";return 5;
            }
            pair_records.insert({b,d,1});
            for(int t=0;t<49;t++){
                // With the first removed site translated to the origin, write
                // the second layer as B+t. The negation of the third is D+t.
                // These are parameters for actual layers, not an extra symmetry.
                Mask second=transform(b,1,1,t);
                Mask third=transform(d,-1,-1,t);
                for(int v:members(highs)){
                    int y=combine_point(1,v,1,t);
                    Mask forbidden=0;
                    for(int z:members(third))forbidden|=bit(combine_point(2,y,-1,z));
                    // A candidate first layer must contain exposed 0. The next
                    // removed point y may use the deleted 0 as its old endpoint.
                    Mask avail=(fixed7::FULL^forbidden)|bit(0);
                    ++anchored_calls;
                    for(Mask a:anchored.search_with_exposed(avail,0)){
                        ++firsttwo;first_masks.insert(a);
                        distinct.insert({a,second,third});
                        full_records.insert({a,second,third});
                        if(admissible(a,second,third)){
                            ++passed;
                            std::cerr<<"possible 57: "<<a<<' '<<second<<' '<<third<<'\n';
                        }
                    }
                }
            }
        }
    }
    std::cout<<"representatives "<<norbit<<" disjoint partners "<<npairs
             <<" unique cross-layer hole in every pair is 0\n"
             <<"anchored searches "<<anchored_calls<<" first-two passes "<<firsttwo
             <<" distinct first layers "<<first_masks.size()<<" distinct layer triples "
             <<distinct.size()<<" admissible triples "<<passed<<'\n';
    if(argc==4){
        std::ifstream pair_file(argv[2]), candidate_file(argv[3]);
        std::array<Mask,3> row;
        std::set<std::array<Mask,3>> expected_pairs;
        std::multiset<std::array<Mask,3>> expected_triples;
        while(pair_file>>row[0]>>row[1]>>row[2])expected_pairs.insert(row);
        while(candidate_file>>row[0]>>row[1]>>row[2])expected_triples.insert(row);
        if(expected_pairs!=pair_records || expected_triples!=full_records)return 7;
        std::cout<<"all disjoint pairs and candidate triples match the comparison files with multiplicity\n";
    }
    return norbit==89 && npairs==50 && firsttwo==2307 && passed==0 ? 0:6;
}
