// Enumerate interval graph colorings, then restore every possible slope to test cycles.
// Usage: c++ -O3 -std=c++17 phase32_cyclic.cpp -o cyclic && ./cyclic 5
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

constexpr int limit = 128;
int p, maximum = 2;
int word[limit], banned[8][8];
std::array<unsigned long long, limit> visited{};
std::array<std::string, limit> example{};

void cyclic_test(int n) {
    if (!example[n].empty()) return;
    int viable=(1<<p)-1;
    for (int y=0;y<n && viable;++y) for (int step=1;2*step<n && viable;++step) {
        int x=(y-step+n)%n, z=(y+step)%n;
        int wrap=x+z-2*y;
        int defect=word[x]+word[z]-2*word[y];
        if (!wrap) continue;  // All of these ordinary midpoint rows already passed.
        for (int slope=0;slope<p;++slope)
            if ((defect+slope*wrap)%p==0) viable &= ~(1<<slope);
    }
    if (viable) {
        int slope=0;
        while (!(viable&(1<<slope))) ++slope;
        for (int i=0;i<n;++i)
            example[n].push_back(char('0'+(word[i]+slope*i)%p));
    }
}

void extend(int n) {
    if (n>=limit-1) { std::cerr<<"Increase word capacity\n"; std::exit(2); }
    maximum=std::max(maximum,n);
    ++visited[n];
    cyclic_test(n);
    int forbidden=0;
    for (int d=1;2*d<=n;++d) forbidden |= banned[word[n-d]][word[n-2*d]];
    for (int v=0;v<p;++v) if (!(forbidden&(1<<v))) {
        word[n]=v;
        extend(n+1);
    }
}

int main(int argc,char** argv) {
    if (argc!=2 || ((p=std::atoi(argv[1]))!=3 && p!=5)) return 1;
    for(int a=0;a<p;++a) for(int b=0;b<p;++b) banned[a][b]=1<<((2*a-b+p)%p);
    word[0]=0; word[1]=0; word[2]=1;
    extend(3);
    std::cout<<"p="<<p<<"; normalized interval maximum "<<maximum
             <<"; none extend to "<<maximum+1<<"\n";
    std::cout<<"1 and 2 have constant maps (no distinct input triple)\n";
    for(int n=3;n<=maximum;++n)
        std::cout<<n<<" "<<visited[n]<<" "<<(example[n].empty()?"-":example[n])<<"\n";
}
