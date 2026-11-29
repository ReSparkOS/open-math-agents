// Independent ternary-cut check. Build with a C++17 compiler.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Bits = std::uint32_t;

bool free_set(Bits bits, int n) {
    for (int d = 1; 2*d < n; ++d)
        if (bits & (bits >> d) & (bits >> (2*d))) return false;
    return true;
}

int triangular(std::array<Bits,3> rows) {
    int answer = 0;
    std::sort(rows.begin(), rows.end());
    do {
        Bits later = 0;
        int independent = 0;
        for (Bits row : rows) {
            if (row & ~later) ++independent;
            later |= row;
        }
        answer = std::max(answer, independent);
    } while (std::next_permutation(rows.begin(), rows.end()));
    return answer;
}

int main() {
    std::vector<Bits> blocks;
    for (Bits i = 0; i < 512; ++i) if (free_set(i, 9)) blocks.push_back(i);
    int best[4][4], count[4][4]{};
    for (auto& row : best) std::fill(std::begin(row), std::end(row), -1);
    int total = 0;
    for (Bits low : blocks) for (Bits mid : blocks) for (Bits high : blocks) {
        Bits set = low + (mid << 9) + (high << 18);
        if (!free_set(set, 27)) continue;
        ++total;
        std::array<Bits,3> last{};
        int size = 0;
        for (int i=0; i<27; ++i) if ((set >> i) & 1) {
            last[i%3] |= Bits(1) << (i/3);
            ++size;
        }
        int a = triangular({low,mid,high}), b = triangular(last);
        if (size > best[a][b]) {
            best[a][b] = size;
            count[a][b] = 0;
        }
        if (size == best[a][b]) ++count[a][b];
    }
    const int maxima[3][3] = {{8,8,10},{8,8,10},{10,10,11}};
    const int frequencies[3][3] = {{27,64,4},{84,2649,14},{12,51,12}};
    assert(total == 293822);
    for (int a=1; a<=3; ++a) for (int b=1; b<=3; ++b) {
        assert(best[a][b] == maxima[a-1][b-1]);
        assert(count[a][b] == frequencies[a-1][b-1]);
    }
    std::cout << total << " sets, 9 classes, all maxima and counts verified\n";
}
