import ImpactApexFan
import ImpactFanShearPath

/-! Both edges of a rotating rarefaction. Matching is tested on the
actual profiles, including stress and temperature. -/
noncomputable section
namespace Kasumi.Impact.Fan
open Coupled Wedge

variable {l m r : Body} {z : X}

namespace Match

theorem trans (h : Match l m z) (j : Match m r z) : Match l r z :=
  ⟨h.state.trans j.state,h.energy.trans j.energy,h.pressure.trans j.pressure,
    h.temperature.trans j.temperature⟩

theorem symm (h : Match l m z) : Match m l z :=
  ⟨h.state.symm,h.energy.symm,h.pressure.symm,h.temperature.symm⟩

end Match

variable (a : Fluid) (u : ℝ) (f : ℝ → ℝ) (x t : ℝ) {d : ℝ}

theorem meet_head (ht : t < z 0) (hz : z 1 = pos (path x t (head a u)) (z 0)) :
    Match (Pulse.branch a u (signal f x t 1 u)) (Shear.body a u f x t) z := by
  rw [path_pos] at hz
  have h := xi_eq x t ht hz
  let w := f (Shear.label a u x t z)
  have e : signal f x t 1 u z = w := by
    unfold signal w
    rw [one_mul,Shear.head_label a u x t ht h]
  have hm : Match (Pulse.branch a u (signal f x t 1 u)) (uniform a u w) z :=
    incoming (y := fun _ => w) e
  exact (hm.trans (head_match a u w x t h)).trans (Shear.frozen a u f x t z).symm

theorem meet_tail (hd : -a.P < d) (ht : t < z 0)
    (hz : z 1 = pos (path x t (tail a u d)) (z 0)) :
    Match (Shear.body a u f x t)
      (Pulse.branch (terminal a d hd) (uStar a u d)
        (signal f x t (rhoStar a d/a.ρ) (uStar a u d))) z := by
  rw [path_pos] at hz
  have h := xi_eq x t ht hz
  let w := f (Shear.label a u x t z)
  have e : w = signal f x t (rhoStar a d/a.ρ) (uStar a u d) z := by
    unfold w signal
    rw [Shear.tail_label a u x t hd ht h]
  apply ((Shear.frozen a u f x t z).trans (tail_match a u w x t hd h)).trans
  exact incoming (x := fun _ => w) e

end Kasumi.Impact.Fan
#print axioms Kasumi.Impact.Fan.Match.trans
#print axioms Kasumi.Impact.Fan.Match.symm
#print axioms Kasumi.Impact.Fan.meet_head
#print axioms Kasumi.Impact.Fan.meet_tail
