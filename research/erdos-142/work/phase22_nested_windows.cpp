// Exact common-center, two-frequency rectangles contained in the given parent.
// Input consists of the occupied residues, separated by whitespace.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

constexpr int prime = 5003, radius = 1450, minimum = 565;
using Row = std::array<int, radius + 1>;

int dist(int v) {
    v %= prime;
    if (v < 0) v += prime;
    return std::min(v, prime - v);
}

int main() {
    std::vector<bool> occupied(prime), parent(prime);
    for (int a; std::cin >> a;) occupied.at(a) = true;
    std::vector<int> ox(prime), oy(prime);
    std::vector<Row> area(radius + 1);
    for (int x = 0; x < prime; ++x) {
        ox[x] = dist(63*x);
        oy[x] = dist(159*x);
        if (ox[x] <= radius && oy[x] <= radius) ++area[ox[x]][oy[x]];
        parent[x] = std::max(dist(63*(x-8)), dist(159*(x-8))) <= radius;
    }
    Row min_y;
    for (int r = 0; r <= radius; ++r) {
        for (int s = 0; s <= radius; ++s) {
            if (r) area[r][s] += area[r-1][s];
            if (s) area[r][s] += area[r][s-1];
            if (r && s) area[r][s] -= area[r-1][s-1];
        }
        min_y[r] = std::lower_bound(area[r].begin(), area[r].end(), minimum)-area[r].begin();
    }
    int best_k = 0, best_n = 1, best_center = 0, best_r = 0, best_s = 0;
    std::int64_t tested = 0;
    for (int c = 0; c < prime; ++c) {
        if (!parent[c]) continue; // the child always contains its center
        Row first_out;
        first_out.fill(radius+1);
        std::vector<std::pair<int,int>> points;
        for (int x = 0; x < prime; ++x) {
            int delta = (x-c+prime)%prime, a = ox[delta], b = oy[delta];
            if (a > radius || b > radius) continue;
            if (!parent[x]) first_out[a] = std::min(first_out[a], b);
            if (occupied[x] && parent[x]) points.emplace_back(b,a);
        }
        std::sort(points.begin(), points.end());
        int first = radius+1;
        for (int r = 0; r <= radius; ++r) {
            first = std::min(first, first_out[r]);
            int lo = min_y[r], hi = first-1;
            if (lo > hi) continue;
            tested += hi-lo+1;
            auto consider = [&](int s, int k) {
                int n = area[r][s];
                if (k*best_n > best_k*n) {
                    best_k=k; best_n=n; best_center=c; best_r=r; best_s=s;
                }
            };
            std::size_t i=0;
            int k=0;
            for (; i<points.size() && points[i].first<=lo; ++i) k += points[i].second<=r;
            consider(lo,k);
            // Between consecutive occupied shells the numerator stays fixed
            // and the denominator increases. Testing each first shell is exact.
            while (i<points.size() && points[i].first<=hi) {
                int s=points[i].first, old=k;
                while (i<points.size() && points[i].first==s) k += points[i++].second<=r;
                if (k>old) consider(s,k);
            }
        }
    }
    std::cout << tested << ' ' << best_center << ' ' << best_r << ' ' << best_s
              << ' ' << best_k << ' ' << best_n << '\n';
}
