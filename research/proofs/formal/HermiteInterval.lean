import HermiteSpectrum
import HermiteSeparation

/-! Real and interval-localized Hermite forms, including multiple roots. All dimensions are finite. The reality test uses one interpolant of the imaginary coordinates. -/
noncomputable section
namespace Kasumi.Buried.Hermite
open Finset
open scoped ComplexConjugate
variable {N : ℕ} {v : ℕ → ℝ} {xs : List ℂ}

variable {a : Range}

def node (p : ℝ) : ℂ := ↑(-(p+3))
def pressure (z : ℂ) := -z.re-3

theorem back {z : ℂ} (h : conj z=z) : node (pressure z)=z := by
  simpa [node,pressure] using Complex.conj_eq_iff_re.mp h

theorem of_pressures (ps : List ℝ) (j : ℕ) :
    coef (ps.map node) j = (coeffs ps j : ℂ) := by
  induction ps generalizing j with
  | nil => cases j <;> simp [coef,coeffs]
  | cons p ps ih =>
    cases j with
    | zero => simp [coef_zero,coefficient_zero]
    | succ j => simp [coef,coeffs,node,ih]

structure Feasible (a : Range) (N : ℕ) (v : ℕ → ℝ) : Prop where
  real : Positive N v 1 0
  low : Positive N v (a.hi+3) 1
  high : Positive N v (-(a.lo+3)) (-1)

theorem sound {A : Train a} (hl : A.points.length=N) (h : ∀ j, coeffs A.points j = v j) :
    Feasible a N v := by
  let U := A.points.map node
  have hu : U.length=N := by rw [List.length_map,hl]
  have hv : ∀ j, coef U j = (v j : ℂ) := fun j => by rw [←h,of_pressures]
  have hr : ∀ z ∈ U, conj z=z := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
    exact Complex.conj_ofReal _
  refine ⟨positive_of_bounds hu hv hr (fun _ _ => by norm_num),
    positive_of_bounds hu hv hr ?_,positive_of_bounds hu hv hr ?_⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    rw [node,Complex.ofReal_re]
    linarith only [(A.valid p hp).2]
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  rw [node,Complex.ofReal_re]
  linarith only [(A.valid p hp).1]

theorem feasible_iff (hn : 0 < N) (hv : Normal N v) :
    Feasible a N v ↔ ∃ A : Train a, A.points.length=N ∧ ∀ j, coeffs A.points j=v j := by
  refine ⟨?_,fun ⟨_,hl,h⟩ => sound hl h⟩
  intro hf
  obtain ⟨U,hu,he,hc⟩ := complex_roots hv
  have hr := real_nodes hn hu he hc hf.real
  have hl := locations hn hu he hr hf.low
  have hh := locations hn hu he hr hf.high
  have hpt : ∀ p ∈ U.map pressure, Admits a p := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    unfold pressure
    exact ⟨by linarith only [hh z hz],by linarith only [hl z hz]⟩
  have hU : (U.map pressure).map node = U := by
    rw [List.map_map]
    exact List.map_congr_left (fun z hz => back (hr z hz)) |>.trans (List.map_id _)
  refine ⟨⟨_,hpt⟩, (List.length_map ..).trans hu, fun j => ?_⟩
  apply Complex.ofReal_injective
  change ((coeffs (U.map pressure) j : ℝ) : ℂ) = _
  rw [←of_pressures,hU,he]

end Kasumi.Buried.Hermite
#print axioms Kasumi.Buried.Hermite.back
#print axioms Kasumi.Buried.Hermite.of_pressures
#print axioms Kasumi.Buried.Hermite.sound
#print axioms Kasumi.Buried.Hermite.feasible_iff
