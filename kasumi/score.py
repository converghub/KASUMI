# /// script
# requires-python = ">=3.12"
# dependencies = ["numpy==2.2.6", "scipy==1.18.1"]
# ///
"""KASUMI, Breath. Original stereo score for the twenty-second camera pass.

Run with uv run score.py. All sources and the room impulse responses are
generated in memory. The score is not part of the interactive application's
audio path.
"""

import wave
from pathlib import Path

import numpy as np
from scipy.signal import butter, fftconvolve, sosfilt


SR = 48_000
N = 20 * SR
T = np.arange(N) / SR
TAU = 2 * np.pi
rng = np.random.default_rng(81127)


def ramp(x):
    u = np.clip(x, 0, 1)
    return u * u * (3 - 2 * u)


def noise(lo, hi, size=N):
    # Pre-roll the filters, especially for the slow variations in bow speed.
    pad = min(round(3 * SR / lo), 3 * SR)
    sos = butter(2, [lo, hi], fs=SR, btype="bandpass", output="sos")
    v = sosfilt(sos, rng.standard_normal(size + pad))[pad:]
    return v / v.std()


def place(bus, source, pan, start=0):
    angle = (pan + 1) * np.pi / 4
    bus[0, start:start + source.size] += source * np.cos(angle)
    bus[1, start:start + source.size] += source * np.sin(angle)


def frequency(key):
    return 440 * 2 ** ((key - 69) / 12)


def bow(bus, key, onset, rise, release, tail, strength, pan):
    # Three independent players. A body's fixed resonances change the partial
    # balance across notes. Let the bow pressure and vibrato wander separately.
    i = max(0, round(SR * onset))
    t = T[i:min(N, round(SR * (release + tail)))]
    f = frequency(key)
    harmonics = np.arange(1, 22)
    hz = harmonics * f
    body = (1 + .37 * np.exp(-((hz - 204) / 56) ** 2)
            + .65 * np.exp(-((hz - 430) / 100) ** 2)
            + .52 * np.exp(-((hz - 960) / 160) ** 2))
    weights = body * harmonics ** -1.41 / (1 + (hz / 1070) ** 2)
    # A cyclic table keeps the drifting pitches continuous and inexpensive.
    grid = TAU * np.arange(4096) / 4096
    for player in (-1, 0, 1):
        waves = np.sin(harmonics[:, None] * grid + rng.uniform(0, TAU, (len(hz), 1)))
        amplitudes = weights * rng.uniform(.82, 1.18, len(hz))
        wavelet = (amplitudes[:, None] * waves).sum(axis=0)
        wavelet /= wavelet.std()
        drift = noise(.15, .73, t.size)
        vibrato = np.sin(TAU * rng.uniform(4, 5.5) * t + drift * .83)
        ratio = 1 + player * .0031 + .0015 * drift + .00145 * vibrato
        phase = (np.cumsum(ratio * (f / SR)) + rng.random()) % 1
        tone = np.interp(phase * grid.size, np.arange(grid.size + 1),
                         np.append(wavelet, wavelet[0]))
        amp = ramp((t - onset + .16 * player) / rise) * ramp((release + tail - t) / tail)
        pressure = 1 + .08 * noise(.3, 2.3, t.size) + .016 * noise(10, 70, t.size)
        place(bus, tone * amp * pressure * strength / np.sqrt(3), pan + .37 * player, i)


def glass(bus, onset, key, strength, pan):
    # A rubbed rim with pairs of slightly split bending modes. The energy
    # in the upper modes dies away before the low, beating resonance.
    i = round(onset * SR)
    t = T[:min(N - i, 8 * SR)]
    f = frequency(key)
    attack = .025 + .036 * np.sin(onset) ** 2
    for ratio, amplitude, decay in [(1, 1, 1.56), (2.03, .23, 1.17), (2.71, .25, .81),
                                    (4.86, .12, .57), (7.96, .08, .35), (11.48, .044, .21)]:
        env = np.exp(-t / decay) * ramp(t / (attack / np.sqrt(ratio)))
        env *= ramp((t[-1] - t) / .4)
        split = rng.uniform(.33, .71) * np.sqrt(ratio)
        for sign, scale in [(-1, 1), (1, .66)]:
            partial = f * ratio + sign * split / 2
            phase = TAU * partial * t + rng.uniform(0, 1.9)
            place(bus, strength * amplitude * scale * env * np.sin(phase), pan + sign * .15, i)
    felt = noise(820, 5800, t.size) * np.exp(-t / .043) * ramp(t / .005)
    place(bus, felt * strength * .16, pan, i)


def air(bus):
    # Each updraft travels from low pressure noise to a lighter, higher wisp.
    for side in (-1, 1):
        wander = noise(.19, .82)
        swish = .68 + .15 * wander + .056 * noise(1.6, 4.7)
        room = .022 * noise(77, 210) + .013 * noise(260, 730) + .005 * noise(1400, 5500)
        place(bus, swish * room, side * .55 + .16 * np.tanh(wander))
    for beat, strength, pan in [(1., .89, -.35), (6., .99, .3),
                                (12., 1.15, -.14), (16., .87, .26)]:
        for delay, lo, hi, amp, rise, tail in [
            (-.15, 51, 147, .059, .40, .64), (.04, 178, 465, .041, .35, .88),
            (.22, 520, 1110, .021, .35, 1.1), (.42, 1190, 3290, .009, .41, 1.34),
            (.68, 3150, 7650, .0048, .54, 1.4),
        ]:
            t = T - beat - delay
            envelope = np.exp(-(t / np.where(t < 0, rise, tail)) ** 2)
            flutter = 1 + .16 * noise(1.1, 5.3)
            wind = amp * strength * envelope * noise(lo, hi) * flutter
            place(bus, wind, pan * np.tanh(1.6 - 2.1 * t) + .13 * np.sin(3 * t))


def reflections(stereo):
    # Unequal first returns followed by a dense and frequency-dependent decay.
    wet = np.zeros_like(stereo)
    t = T[:5 * SR]
    for side in (0, 1):
        impulse = np.zeros_like(t)
        for cutoff, rt60, gain in [(8400, 1.95, .48), (4300, 3.9, .58), (1900, 5.2, .45)]:
            decay = ramp((t - .026) / .052) * np.exp(-6.908 * t / rt60)
            filtered = sosfilt(butter(1, cutoff, fs=SR, output="sos"), rng.standard_normal(t.size))
            impulse += gain * filtered * decay / np.linalg.norm(decay)
        for k in range(16):
            shift = round((.016 + .0054 * k + rng.uniform(-.002, .002)) * SR)
            impulse[shift] += rng.choice([-1, 1]) * .124 * np.exp(-k / 12)
        source = .76 * stereo[side] + .38 * stereo[1 - side]
        wet[side] = fftconvolve(source, impulse)[:N]
    return wet


def halo(bus):
    # Air drifting across a resonant rim, with narrow noise bands in place
    # of a stable pitch. Let each resonance bloom just after the updraft.
    for onset, end, key, strength, pan in [
        (-1., 5., 69, .026, -.34), (1., 8., 76, .025, .48), (4.1, 10.7, 71, .025, -.48),
        (8.8, 15.8, 74, .028, .37), (10.8, 16.8, 66, .021, -.48),
        (13.3, 20., 69, .022, .18), (14., 21., 76, .016, .43),
    ]:
        u = (T - onset) / (end - onset)
        env = ramp(u / .53) * ramp((1 - u) / .44)
        for multiple, depth in [(1, .83), (2, .28), (3.01, .18), (4.018, .09)]:
            hz = frequency(key) * multiple
            ring = noise(hz * .993, hz * 1.007)
            place(bus, ring * strength * env * depth, pan)


def render():
    silk, rim, draft = (np.zeros((2, N)) for _ in range(3))
    # Sustain common tones through the D, G, B minor and D voicings.
    for note in [
        (38, -2., 2.8, 4.4, 3.8, .16, 0), (45, -2., 2.4, 5.2, 2.4, .083, -.24),
        (52, -1., 3.4, 3.7, 2.7, .056, .38), (54, 1.7, 2.8, 7.0, 2.4, .045, -.38),
        (43, 3.7, 3.1, 8.7, 2.8, .13, -.08), (50, 4.5, 2.7, 12.1, 3.9, .087, .24),
        (59, 4., 3.4, 8.2, 3.4, .054, -.35), (64, 6.6, 3.3, 10.7, 3.1, .027, .46),
        (47, 8.7, 3.1, 13.3, 2.7, .143, -.08), (57, 8.3, 3.5, 15.4, 3.5, .068, .36),
        (54, 9.8, 2.7, 16.8, 3.8, .047, -.31), (38, 12.9, 3., 17.9, 3., .163, .02),
        (45, 13.1, 3., 17.4, 3.4, .081, -.29), (64, 14., 3., 16.7, 3.2, .024, .45),
    ]:
        bow(silk, *note)
    for note in [
        (.83, 69, .117, -.29), (3.18, 76, .051, .39), (5.86, 71, .095, .09),
        (8.76, 66, .064, -.38), (11.73, 74, .092, .31), (12.81, 69, .056, -.12),
        (15.68, 64, .062, .39), (16.35, 62, .111, -.28),
    ]:
        glass(rim, *note)
    air(draft)
    halo(silk)
    mix = .64 * silk + .71 * rim + 1.14 * draft
    mix += reflections(.72 * silk + .89 * rim + .49 * draft)
    mix = sosfilt(butter(2, 35, fs=SR, btype="highpass", output="sos"), mix)
    mid = (mix[0] + mix[1]) * .5
    sides = sosfilt(butter(1, 132, fs=SR, btype="highpass", output="sos"), (mix[0] - mix[1]) * .5)
    final = np.stack([mid + sides, mid - sides])
    final *= ramp(T / .34) * ramp((T[-1] - T) / .94)
    return .63 * final.T


def main():
    out = Path(__file__).resolve().parent / "build" / "breath.wav"
    out.parent.mkdir(exist_ok=True)
    mix = render()
    if mix.shape != (N, 2) or not np.isfinite(mix).all() or np.max(np.abs(mix)) >= .95:
        raise ValueError("invalid mix or insufficient headroom")
    # 24-bit interleaved signed PCM. Quantize once, after the full stereo mix.
    samples = np.ascontiguousarray(np.rint(mix * (2 ** 23 - 1)), dtype="<i4")
    with wave.open(str(out), "wb") as stream:
        stream.setparams((2, 3, SR, N, "NONE", "not compressed"))
        stream.writeframes(samples.view(np.uint8).reshape(-1, 4)[:, :3].tobytes())
    print(f"{out.name}  {N/SR:.3f} s  {SR} Hz  stereo  peak {np.max(np.abs(mix)):.4f}")


if __name__ == "__main__":
    main()
