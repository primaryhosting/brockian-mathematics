// Exhaustive reduced common-denominator search for squarefree integer areas.
// Compile with c++ -O3 -std=c++17 height.cpp -o height
// stdout: one minimum-denominator certificate for each represented area.
// Optional last argument --all prints all primitive certificates instead.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
struct Row { U a = 0, b = 0, c = 0, d = 0; };

U parameter(const std::string& s) {
    if (s.empty() || s.size() > 7 || s.find_first_not_of("0123456789") != std::string::npos)
        throw std::invalid_argument("expected an integer between 1 and 1000000");
    const U value = std::stoull(s);
    if (value < 1 || value > 1000000) throw std::invalid_argument("parameter out of range");
    return value;
}
void print(U s, const Row& r) {
    std::cout << s << ',' << r.a << ',' << r.b << ',' << r.c << ',' << r.d << '\n';
}
int main(int argc, char** argv) try {
    const U N = argc > 1 ? parameter(argv[1]) : 1000000;
    const U D = argc > 2 ? parameter(argv[2]) : 1000000;
    const bool all = argc > 3 && std::string(argv[3]) == "--all";
    if (argc > 4 || (argc == 4 && !all))
        throw std::invalid_argument("usage: height [max_area [max_denominator [--all]]]");
    const U M = N * D * D;
    U cap = 1;
    while ((cap+1) * cap * (cap+2) <= M) ++cap;

    // Write every integer i = core[i] * root[i]^2 with squarefree core.
    std::vector<std::uint32_t> root(2*cap+1), core(2*cap+1);
    for (U d = 1; d*d <= 2*cap; ++d)
        for (U i = d*d; i <= 2*cap; i += d*d)
            root[i] = d;
    for (U i = 1; i <= 2*cap; ++i)
        core[i] = i / (root[i]*root[i]);

    std::vector<Row> best(N+1);
    U visited = 0, certificates = 0;
    std::cout << "s,a,b,c,d\n";
    for (U u = 2; u <= cap; ++u) {
        // If A = u v (u-v)(u+v) <= M, then min(v,u-v) <= floor(4M / 3u^3).
        const U width = std::min(u-1, (4*M) / (3*u*u*u));
        auto scan = [&](U lo, U hi) {
            // Opposite parity is necessary in Euclid's primitive parametrization.
            if ((lo & 1) == (u & 1)) ++lo;
            for (U v = lo; v <= hi; v += 2) {
                ++visited;
                // These four factors are pairwise coprime when gcd(u,v) = 1.
                // Reject excessive products before paying for the gcd test.
                const U s = U(core[u]) * core[v] * core[u-v] * core[u+v];
                if (s > N) continue;
                const U d = U(root[u]) * root[v] * root[u-v] * root[u+v];
                if (d > D || std::gcd(u,v) != 1) continue;
                if (s*d*d != u*v*(u-v)*(u+v)) throw std::logic_error("area mismatch");
                Row r{u*u-v*v, 2*u*v, u*u+v*v, d};
                if (r.a > r.b) std::swap(r.a,r.b);
                ++certificates;
                if (all) print(s,r);
                if (best[s].d == 0 || d < best[s].d) best[s] = r;
            }
        };
        scan(1,width);
        scan(std::max(width+1, u-width),u-1);
    }
    U found = 0;
    for (U s = 1; s <= N; ++s)
        if (best[s].d) {
            ++found;
            if (!all) print(s,best[s]);
        }
    std::cerr << "Area limit " << N << ", denominator limit " << D << ", parameter limit " << cap
              << "\nOpposite-parity candidates visited " << visited
              << "\nReduced triangles " << certificates << "\nDistinct squarefree areas " << found << '\n';
    if (!std::cout) return 1;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
