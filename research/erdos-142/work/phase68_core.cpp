#include <algorithm>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using I=long long;
struct P {
    I x,y;
    auto operator<=>(const P&)const=default;
    P operator+(P q)const{return {x+q.x,y+q.y};}
};
using Poly=vector<P>;
__int128 cross(P a,P b,P c){return (__int128)(b.x-a.x)*(c.y-a.y)-(__int128)(b.y-a.y)*(c.x-a.x);}
Poly hull(Poly pts){
    sort(pts.begin(),pts.end());pts.erase(unique(pts.begin(),pts.end()),pts.end());
    if(pts.size()<3)return pts;
    Poly result;
    for(int side=0;side<2;side++){
        Poly edge;
        for(P p:pts){
            while(edge.size()>=2&&cross(edge[edge.size()-2],edge.back(),p)<=0)edge.pop_back();
            edge.push_back(p);
        }
        edge.pop_back();result.insert(result.end(),edge.begin(),edge.end());
        reverse(pts.begin(),pts.end());
    }
    return result;
}
bool contains(const Poly& h,P p){
    if(h.size()==1)return p==h[0];
    if(h.size()==2)return cross(h[0],h[1],p)==0 && h[0]<=p && p<=h[1];
    int b=1,e=h.size()-1;
    if(cross(h[0],h[b],p)<0||cross(h[0],h[e],p)>0)return false;
    while(e-b>1){int j=(e+b)/2;if(cross(h[0],h[j],p)>=0)b=j;else e=j;}
    return cross(h[b],h[e],p)>=0;
}
struct Site{P p;int k;vector<int> cells;};
int main(int argc,char**argv){
    ifstream in(argv[1]); I D;int ng,np;in>>D>>ng>>np;
    vector<Site>sites;map<P,int> ids;Poly keys;
    for(int i=0;i<np;i++){
        P p;int n;in>>p.x>>p.y>>n;
        P key={(2*p.x)%D,(2*p.y)%D};
        if(!ids.count(key)){ids[key]=keys.size();keys.push_back(key);}
        Site s{p,ids[key],{}}; while(n--){int g;in>>g;s.cells.push_back(g);}
        sites.push_back(s);
    }
    vector<int>live(keys.size(),1);int prev=keys.size();
    for(int stage=0;prev;stage++){
        vector<Poly> cells(ng);
        for(auto&s:sites)if(live[s.k])for(int g:s.cells)cells[g].push_back(s.p);
        for(Poly& c:cells)c=hull(c);
        vector<int> protect(keys.size());
        for(int i=0;i<ng;i++)if(!cells[i].empty())
          for(int j=0;j<=i;j++)if(!cells[j].empty()){
            Poly sums;set<P> nontriv;
            for(P a:cells[i])for(P b:cells[j]){
                sums.push_back(a+b);
                if(a!=b)nontriv.insert(a+b);
            }
            auto h=hull(sums);set<P> bad;
            I xl=2*D,xh=0,yl=2*D,yh=0;
            for(P p:h){
                xl=min(xl,p.x);xh=max(xh,p.x);yl=min(yl,p.y);yh=max(yh,p.y);
                if(!nontriv.count(p))bad.insert(p);
            }
            for(int k=0;k<(int)keys.size();k++)if(live[k]&&!protect[k]){
                for(I x=keys[k].x;x<=xh;x+=D)if(x>=xl)
                  for(I y=keys[k].y;y<=yh;y+=D)if(y>=yl){
                    P p{x,y}; if(!bad.count(p)&&contains(h,p))protect[k]=1;
                  }
            }
          }
        int count=std::count(protect.begin(),protect.end(),1);
        if(count==prev||count==0){
            cout<<np<<" sites, "<<keys.size()<<" fibres, "<<stage+1<<" rounds, core "<<count<<endl;
            for(int k=0;k<(int)keys.size();k++)if(protect[k])cout<<keys[k].x<<" "<<keys[k].y<<"\n";
            break;
        }
        live.swap(protect);prev=count;
    }
}
