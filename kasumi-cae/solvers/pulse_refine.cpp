// Fixed-step RK4 for the two standard feedback.Model pulses. The interior
// mass and initial volume are m = 1/(2n); the last face has shell inertia only.
#include <algorithm>
#include <cmath>
#include <numbers>
#include <vector>

namespace {
using State = std::vector<double>;
enum Integral { Outer, Compression, Bulk, Drag, Liquid, Solid, Count };
constexpr int columns = 5 + Count;
constexpr double kappa = 0.015;

// Store K - m^2 directly, for the small excess and bias readouts.
bool rates(int n, double t, double amplitude, const State& z, State& dz,
           State& pressure, double& min_volume, double* row = nullptr) {
    const double m = 0.5 / n;
    const double *Q = z.data(), *H = Q + n, *change = H + n;
    double *dQ = dz.data(), *dH = dQ + n, *dK = dH + n, *loss = dK + n;
    double excess = 0, rate = 0, internal = 0, kinetic = 0;
    loss[Bulk] = loss[Compression] = 0;
    for (int i = 0; i < n; ++i) {
        const double v = (Q[i] - (i ? Q[i - 1] : 0)) / 2;
        const double d = H[i] - (i ? H[i - 1] : 0);
        if (!(v > 0 && change[i] >= 0)) return false;
        min_volume = std::min(min_volume, v);
        const double u = (m * m + change[i]) / v;
        pressure[i] = (u - kappa * d) / v;
        dQ[i] = 2 * H[i];
        dK[i] = kappa * d * d;
        loss[Bulk] += dK[i] / v;
        loss[Compression] -= u * d / v;
        if (row) {
            internal += u;
            excess += change[i] / v;
            rate -= (change[i] / v) * d / v;
            if (i < n - 1) kinetic += m * H[i] * H[i] / (2 * Q[i]);
        }
    }
    for (int i = 0; i < n - 1; ++i)
        dH[i] = H[i] * H[i] / Q[i] + Q[i] / m * (pressure[i] - pressure[i + 1]);

    // Tube(1.0) with liquid and solid areas 1/8, 1/4.
    const double q = Q[n - 1], h = H[n - 1];
    const double l = std::log1p(0.25 / q), r = std::log1p(0.5 / (q + 0.25));
    const double a = 1 / q - 1 / (q + 0.25);
    const double b = 1 / (q + 0.25) - 1 / (q + 0.75);
    const double mass = (l + 3 * r) / 2;
    const double strain = std::log(1.4) - r;
    const double spring = strain + (q - 1) * b;
    const double drag = h * l / 8, liquid = h * a / 16, solid = h * b / 8;
    const double resistance = drag + liquid + solid + spring - h * h * (a + 3 * b) / 2;
    const double pulse = t < 1 ? std::sin(std::numbers::pi * t) : 0;
    const double external = 1 + amplitude * pulse * pulse;
    dH[n - 1] = (pressure[n - 1] - external - resistance) / mass;
    loss[Outer] = -external * h;
    loss[Drag] = h * drag;
    loss[Liquid] = h * liquid;
    loss[Solid] = h * solid;
    if (row) {
        const double* integrals = change + n;
        row[0] = min_volume; // Running minimum over all RK stages.
        row[1] = excess - integrals[Bulk];
        row[2] = rate;
        row[3] = internal;
        row[4] = kinetic + mass * h * h / 2 + (q - 1) * strain / 2;
        std::copy_n(integrals, Count, row + 5);
    }
    return true;
}
}  // namespace

// Each row is an accepted endpoint. Axial motion and slip are analytic.
extern "C" int pulse_refine(int n, int steps, double amplitude, double* rows,
                            int width) noexcept try {
    if (width != columns || n < 1 || n > 4096 || steps < 2 || steps % 2) return -1;
    const int size = 3 * n + Count;
    State z(size), tmp(size), correction(size), pressure(n);
    State a(size), b(size), c(size), d(size);
    for (int i = 0; i < n; ++i) z[i] = double(i + 1) / n;
    const double dt = 2.0 / steps;
    double min_volume = 0.5 / n;
    for (int j = 0; j <= steps; ++j, rows += width) {
        const double t = j * dt;
        if (!rates(n, t, amplitude, z, a, pressure, min_volume, rows)) return j + 1;
        if (j == steps) break;
        auto stage = [&](double increment, const State& slope, State& out) {
            for (int i = 0; i < size; ++i) tmp[i] = z[i] + increment * slope[i];
            return rates(n, t + increment, amplitude, tmp, out, pressure, min_volume);
        };
        if (!stage(dt / 2, a, b) || !stage(dt / 2, b, c) || !stage(dt, c, d))
            return j + 1;
        for (int i = 0; i < size; ++i) {
            // Compensated updates keep the face differences accurate at small dt.
            const double dy = dt / 6 * (a[i] + 2 * (b[i] + c[i]) + d[i]) - correction[i];
            const double next = z[i] + dy;
            correction[i] = (next - z[i]) - dy;
            z[i] = next;
        }
    }
    return 0;
} catch (...) {
    return -1;
}
