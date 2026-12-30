import ImpactReleaseChart

/-! Axial wave fronts and the interior slip plane in the released liquid.
The transverse traction and flux both switch off at the lip. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge

variable (d : Setup) (a : Fluid) (u x t : ℝ) (b i : Bool) {q : ℝ} {z : X}

theorem axial_current (j : Channel) (s : ℝ) (z : X) :
    through (j.flow (branch d a u x t b i)) s z =
      through (j.flow (Fan.body a u (lateral d b i z) x t)) s z := by
  have he (n : Axis) : traction (branch d a u x t b i) n 1 z =
      traction (Fan.body a u (lateral d b i z) x t) n 1 z := by
    change stress (branch d a u x t b i) z n 0 =
      stress (Fan.body a u (lateral d b i z) x t) z n 0
    rw [pressure,Fan.stress_eq]
    rfl
  have ht (B : Body) (n : Axis) : traction B n 0 z = 0 := rfl
  have hq (B : Body) : thermal B 1 z = mass B 1 z * B.e z + B.q z 0 := rfl
  have hq' (B : Body) : thermal B 0 z = mass B 0 z * B.e z + 0 := rfl
  have hm (B : Body) : mass B 1 z = B.ρ z * B.v z 0 := rfl
  have hm' (B : Body) : mass B 0 z = B.ρ z * 1 := rfl
  cases j <;> simp only [through,Channel.flow,total_formula,momentum,he,ht,hq,hq',hm,hm',kinetic] <;>
    simp [branch,Fan.body]

theorem same_flux {L R : Body} (h : Fan.Match L R z) (j : Channel) (s : ℝ) :
    through (j.flow L) s z = through (j.flow R) s z := by
  have hw := (carry (s := s) h).jump_rate j
  rw [add_zero,mul_zero] at hw
  exact (sub_eq_zero.mp hw).symm

theorem front (ht : t < z 0) (hz : z 1 = pos (left a u x t) (z 0))
    (j : Channel) (s : ℝ) :
    through (j.flow (wet d a u b i)) s z =
      through (j.flow (branch d a u x t b i)) s z := by
  rw [left,path_pos] at hz
  rw [wet_through,axial_current]
  have h : Fan.Match (Pulse.branch a u (lateral d b i))
      (Fan.uniform a u (lateral d b i z)) z := incoming (y := fun _ => lateral d b i z) rfl
  exact same_flux (h.trans (Fan.head_match a u _ x t (Fan.xi_eq x t ht hz))) j s

theorem rear (hq : -a.P < q) (ht : t < z 0) (hz : z 1 = pos (right a u x t q) (z 0))
    (j : Channel) (s : ℝ) :
    through (j.flow (branch d a u x t b i)) s z =
      through (j.flow (tail d a u b i q hq)) s z := by
  rw [right,path_pos] at hz
  rw [tail,wet_through,axial_current]
  have h : Fan.Match (Fan.uniform (Fan.terminal a q hq) (Fan.uStar a u q) (lateral d b i z))
      (Pulse.branch (Fan.terminal a q hq) (Fan.uStar a u q) (lateral d b i)) z :=
    incoming (x := fun _ => lateral d b i z) rfl
  exact same_flux ((Fan.tail_match a u _ x t hq (Fan.xi_eq x t ht hz)).trans h) j s

theorem transverse (j : Channel) (z : X) :
    j.flow (branch d a u x t false i) 2 (lip false z) =
      j.flow (branch d a u x t true i) 2 (lip true z) := by
  have hm (b : Bool) : mass (branch d a u x t b i) 2 (lip b z) = 0 :=
    mul_zero _
  have hc (b : Bool) : thermal (branch d a u x t b i) 2 (lip b z) = 0 := by
    rw [thermal,hm,zero_mul,zero_add]
    change _ * (_ * y b (lip b z)) = 0
    cases b <;> simp [y,lip,point]
  have ht (b : Bool) (n : Axis) : traction (branch d a u x t b i) n 2 (lip b z) =
      if n = 1 then -(Fan.P a u (Fan.xi x t z) - a.g.pInf) else 0 := by
    change stress (branch d a u x t b i) (lip b z) n 1 = _
    rw [pressure]
    rfl
  cases j <;> simp only [Channel.flow,total_formula,momentum,hm,hc,ht,zero_mul]
  simp [Fin.sum_univ_three,branch,axial]

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.axial_current
#print axioms Kasumi.Impact.Film.Release.same_flux
#print axioms Kasumi.Impact.Film.Release.front
#print axioms Kasumi.Impact.Film.Release.rear
#print axioms Kasumi.Impact.Film.Release.transverse
