"""Additional tests. Storage is a prescribed coefficient in a frozen pressure stage."""
from dataclasses import dataclass
from fractions import Fraction as Q

import numpy as np

from cascade_band import problem, require


POLES = {"unit": (Q(3, 4), 1, 12), "dense": (Q(3, 2), 16, 9)}
OFFSETS = (Q(0), *(Q(s, 1 << k) for k in (49, 36, 30, 26, 20, 17, 12, 8, 4, 0)
                   for s in (-1, 1)))
# The first entry is the incompressible limit. Positive values are reference
# Mach numbers in the linear pressure law documented in the README.
MACH = (0., *(2.**j for j in (-40, -30, -20, -10, -6, -3, -1, 0, 1, 2, 4, 6, 8, 10)))


@dataclass(frozen=True)
class Pole:
    name: str
    shape: tuple = (5, 4, 4)
    w: int = 3
    first: int = 1
    contrast: int = 1
    steps: int = len(OFFSETS)

    @property
    def storage(self):
        return float(POLES[self.name][0])

    def profiles(self):
        return None, np.zeros(self.shape[0])

    def data(self, frame):
        a, density, center = POLES[self.name]
        rho, storage, u = problem(self.shape, self.w, self.contrast, float(a), 2)
        value = center + OFFSETS[frame]
        require(Q(float(value)) == value, "rounded pole parameter")
        rho[2] = density
        storage[2] = float(value)
        storage[0] = storage[-1] = 0.
        return rho, storage, u


@dataclass(frozen=True)
class Acoustic:
    """One prescribed-density, unit-step acoustic block per frame."""
    label: str
    contrast: int
    mach: float
    shape: tuple = (12, 8, 8)
    w: int = 6
    first: int = 2
    steps: int = 2

    @property
    def name(self):
        return f"{self.label}_{MACH.index(self.mach):02d}"

    @property
    def storage(self):
        return self.mach**2

    def profiles(self):
        return None

    def data(self, frame):
        rho, storage, u = problem(self.shape, self.w, self.contrast, self.storage, frame,
                                  "three" if self.label == "fronts" else "wave", self.first)
        if self.label == "layer":
            storage[self.first + 2] *= 32.
        elif self.label == "fronts":
            i, j, k = np.indices(self.shape)
            inside = (i > self.first) & (i < self.first + self.w - 1)
            storage[inside] *= np.exp2(((i + 3*j + 5*k + frame) % 5 - 2)[inside])
        return rho, storage, u


def sweep():
    return [Acoustic(name, ratio, m)
            for name, ratio in (("layer", 1), ("wave", 1000), ("fronts", 2700))
            for m in MACH]
