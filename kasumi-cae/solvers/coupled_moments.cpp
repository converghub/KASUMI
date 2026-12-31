// Weighted cross-moments of integer velocity polynomials. The proof and
// portable implementation use unbounded integers. Report any overflow to
// the caller so that it can fall back to the unbounded computation.
#include <cstddef>
#include <cstdint>

using Word = std::int64_t;
using Wide = __int128;

extern "C" int grid_moments(std::size_t rows, std::size_t order,
                            const Word* values, const Word* damping,
                            const Word* channels, std::uint64_t* result) {
    for (std::size_t i = 0; i < order; ++i) {
        for (std::size_t j = i; j < order; ++j) {
            Wide totals[4] = {};
            const Word* x = values + rows * i;
            const Word* y = values + rows * j;
            for (std::size_t r = 0; r < rows; ++r) {
                if (damping[r] == 0) continue;
                const auto k = static_cast<std::uint64_t>(channels[r]);
                Word weight;
                if (k > 3 || __builtin_mul_overflow(damping[r], x[r], &weight) ||
                    __builtin_add_overflow(totals[k], Wide(weight) * y[r], &totals[k]))
                    return 0;
            }
            for (const auto v : totals) {
                const auto bits = static_cast<unsigned __int128>(v);
                *result++ = std::uint64_t(bits);
                *result++ = std::uint64_t(bits >> 64);
            }
        }
    }
    return 1;
}
