// Batched exact two-sum lookup. Input is little-endian, signed 128-bit
// packed coefficients. A modular filter never discards a collision.
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Key = __int128_t;
using U = std::uint32_t;
using W = std::uint64_t;
constexpr W prime = (W{1} << 61) - 1;
static_assert(std::endian::native == std::endian::little);

template<class T> T get() {
    T x;
    if (!std::cin.read(reinterpret_cast<char*>(&x), sizeof x)) std::exit(2);
    return x;
}
Key read_key() {
    Key x = get<Key>();
    constexpr Key limit = Key{1} << 120;
    if (x <= -limit || x >= limit) std::exit(3);
    return x;
}
W project(Key x) {
    auto u = (x % prime) * 11400714819323198485ULL % prime;
    return W(u < 0 ? u + prime : u);
}
U count() {
    U n = get<U>();
    if (n > 20000000) std::exit(4);
    return n;
}
int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    U n = count(), groups = count(), bits = 12;
    while ((1U << bits) < n * 32ULL && bits < 27) ++bits;
    U size = 1U << bits, mask = size - 1;
    std::vector<Key> target(n);
    std::vector<U> head(size/8,n), next(n), filter(size/32);
    for (U j=0; j<n; ++j) {
        target[j] = read_key();
        U h = U(project(target[j])) & mask;
        next[j] = head[h >> 3];
        head[h >> 3] = j;
        filter[h >> 5] |= 1U << (h & 31);
    }
    for (U g=0; g<groups; ++g) {
        U m = count(), rows = count();
        std::vector<Key> y(m);
        std::vector<W> residues(m);
        for (U j=0; j<m; ++j) residues[j] = project(y[j] = read_key());
        for (U i=0; i<rows; ++i) {
            Key x = read_key();
            W a = project(x);
            U end = count();
            if (end > m) return 5;
            for (U j=0; j<end; ++j) {
                W s = a + residues[j];
                U h = U(s - (s >= prime ? prime : 0)) & mask;
                if (!(filter[h >> 5] & (1U << (h & 31)))) continue;
                for (U k=head[h >> 3]; k<n; k=next[k])
                    if (target[k] == x + y[j])
                        std::cout << g << ' ' << i << ' ' << j << ' ' << k << '\n';
            }
        }
    }
    if (std::cin.peek() != EOF) return 6;
}
