import ImpactCylinderRimSymmetry

/-! Recovery from energy readings alone, with prescribed independent absolute
error. The wall paths and the field values are excluded from the observations. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Crossing (Profile)
open Rail (Rig)
open Rim (Arc)
open Curved (shock)

variable (r : Rig) (f : Profile) (c : Arc) (v : Vec) (i j : Bool)

abbrev Bands := ℝ → ℝ → ℝ
def stream (T : ℝ) : Bands := fun a b => flux r f c v T a b .energy
def halfVertical (c : Arc) (T : ℝ) (u : Bands) :=
  (u (-(c.R/2)) 0 + u 0 (c.R/2)) / (2 * mainGain c T)
def halfLateral (c : Arc) (T : ℝ) (u : Bands) :=
  (u (-(c.R/2)) 0 - u 0 (c.R/2)) / (2 * sideGain c T)
def wholeVertical (c : Arc) (T : ℝ) (u : Bands) :=
  u (-(c.R/2)) (c.R/2) / (2 * mainGain c T)
def close (c : Arc) (ε : ℝ) (u w : Bands) :=
  ∀ a b, Band c a b → |u a b - w a b| ≤ ε

variable {r c v} {T ε : ℝ}

theorem gain_equations (c : Arc) (hT : 0 < T) (u : Bands) :
    mainGain c T * halfVertical c T u + sideGain c T * halfLateral c T u = u (-(c.R/2)) 0 ∧
    mainGain c T * halfVertical c T u - sideGain c T * halfLateral c T u = u 0 (c.R/2) := by
  have h := (gains c hT).1
  have k := h.trans (gains c hT).2
  unfold halfVertical halfLateral
  constructor <;> field_simp <;> ring

theorem scalar_diamond (x y t : ℝ) :
    |x + y| ≤ t ∧ |x - y| ≤ t ↔ |x| + |y| ≤ t := by
  rw [abs_le,abs_le]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  all_goals try rw [abs_of_nonneg hx]
  all_goals try rw [abs_of_nonpos hx]
  all_goals try rw [abs_of_nonneg hy]
  all_goals try rw [abs_of_nonpos hy]
  all_goals constructor
  all_goals first | rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩; linarith | intro h; constructor <;> constructor <;> linarith

theorem half_region (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k) (c : Arc) (v : Vec) (u : Bands) :
    |u (-(c.R/2)) 0 - leftFlux r f c v T| ≤ ε ∧
    |u 0 (c.R/2) - rightFlux r f c v T| ≤ ε ↔
    mainGain c T * |halfVertical c T u - v 1| +
      sideGain c T * |halfLateral c T u - v 2| ≤ ε := by
  obtain ⟨hs,hm⟩ := gains c hT
  obtain ⟨hl,hr⟩ := half_transfer f v c hT ht
  obtain ⟨ha,hb⟩ := gain_equations c hT u
  have he := scalar_diamond (mainGain c T * (halfVertical c T u - v 1))
    (sideGain c T * (halfLateral c T u - v 2)) ε
  rw [abs_mul,abs_mul,abs_of_pos hs,abs_of_pos (hs.trans hm)] at he
  rw [← he]
  have h₁ : u (-(c.R/2)) 0 - leftFlux r f c v T =
      mainGain c T * (halfVertical c T u - v 1) + sideGain c T * (halfLateral c T u - v 2) := by
    linarith only [ha,hl]
  have h₂ : u 0 (c.R/2) - rightFlux r f c v T =
      mainGain c T * (halfVertical c T u - v 1) - sideGain c T * (halfLateral c T u - v 2) := by
    linarith only [hb,hr]
  rw [h₁,h₂]

theorem band_bound (hT : 0 < T) (ht : T ≤ r.d.ν / r.d.k) {u : Bands}
    (h : close c ε u (stream r f c v T)) :
    |halfVertical c T u - v 1| + |halfLateral c T u - v 2| ≤ ε / sideGain c T ∧
    |wholeVertical c T u - v 1| ≤ ε / (2 * mainGain c T) := by
  obtain ⟨hs,hm⟩ := gains c hT
  have hh := (half_region f hT ht c v u).mp ⟨h _ _ (left_band c), h _ _ (right_band c)⟩
  have hf := h _ _ (wide c)
  rw [stream,(full_transfer f v c hT ht).2.2.2.2] at hf
  constructor
  · rw [le_div_iff₀' hs,mul_add]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right hm.le (abs_nonneg _)) _).trans hh
  have hq := hs.trans hm
  have he : wholeVertical c T u - v 1 =
      (u (-(c.R/2)) (c.R/2) - 4*T*c.σ*v 1) / (2*mainGain c T) := by
    unfold wholeVertical
    field_simp
    unfold mainGain
    ring_nf
    simp
  rw [he,abs_div,abs_of_pos (by positivity : 0 < 2 * mainGain c T)]
  exact div_le_div_of_nonneg_right hf (by positivity)

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.gain_equations
#print axioms Kasumi.Impact.Atlas.Cylinder.scalar_diamond
#print axioms Kasumi.Impact.Atlas.Cylinder.half_region
#print axioms Kasumi.Impact.Atlas.Cylinder.band_bound
