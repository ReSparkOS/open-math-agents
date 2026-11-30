// Exact progression mass for a complete selector on a 4n grid: ratio=score/n².
// Compile with c++ -O3 -std=c++17 then give the desired n as the argument.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    int n = std::atoi(argv[1]);
    if (n < 1 || n > 14) return 1;
    std::vector<int> tags(n), sites(n), hits(4*n), best_sites;
    int best=4*n*n;
    long long count=0;
    // The order-four translation sets the lift of the first pixel to zero.
    for (;;) {
        std::fill(hits.begin(),hits.end(),0);
        for (int j=0;j<n;j++) {
            sites[j]=j+n*tags[j];
            hits[sites[j]]=1;
        }
        std::vector<int> mid(8*n);
        for(int s=0;s<8*n;s++) {
            int p=s/2,r=((s+1)/2)%(4*n);
            mid[s]=hits[p]+hits[r]+hits[(p+2*n)%(4*n)]+hits[(r+2*n)%(4*n)];
        }
        int score=0;
        for(int j=0;j<n;j++) {
            score += mid[2*sites[j]];
            for(int k=0;k<j;k++)score+=2*mid[sites[j]+sites[k]];
        }
        if(score<best){best=score;best_sites=sites;}
        count++;
        int j=1;
        while (j<n && ++tags[j]==4){tags[j]=0;j++;}
        if (j==n) break;
    }
    std::cout << "n " << n << " cases " << count << " minimum " << best << "/" << n*n << " sites";
    for(int site:best_sites) std::cout<<" "<<site;
    std::cout<<"\n";
}
