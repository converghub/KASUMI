import ImpactAdaptiveEscape

/-! At every sufficiently interior state, the error of a finite tree pays for both its actual pointwise bias and the unresolved signed displacements on its observed branch. -/
noncomputable section
namespace Kasumi.Impact.Port.Adaptive
open Cone Finset

open Atlas.Cylinder Hull.Acquisition
variable {Q J : Type} {n : ℕ} {A : Q → (J → ℝ) →ₗ[ℝ] ℝ}
variable {G : Fin 8 → (J → ℝ) →ₗ[ℝ] ℝ} {e y : Q → ℝ} {x v : J → ℝ}
variable {U : Set (J → ℝ)} {tr : Survey Q n} {R : EightVector} {a : ℝ}


def slack (A : Q → (J → ℝ) →ₗ[ℝ] ℝ) (e : Q → ℝ) (x : J → ℝ) (y : Q → ℝ) (i : Q) :=
  e i - |offset A x y i|

def Invisible (A : Q → (J → ℝ) →ₗ[ℝ] ℝ) (e : Q → ℝ) (qs : List Q) (v : J → ℝ) :=
  ∀ i ∈ qs, |A i v| ≤ e i

theorem star {qs : List Q} : Star (Invisible A e qs) := by
  intro v hv t ht hu i hi
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg ht]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (hv i hi)

theorem room_bound (hc : Accurate A G e U tr R) (hr : Room G U x a)
    (hy : ∀ i, |offset A x y i| ≤ e i)
    (hv : Invisible A (slack A e x y) (used y tr) v)
    (ha : ∀ j, |G j v| ≤ a) (j : Fin 8) :
    |G j v| + |bias G x y tr j| ≤ R j := by
  have h (w : J → ℝ) (hw : Invisible A (slack A e x y) (used y tr) w)
      (hb : ∀ j, |G j w| ≤ a) : |G j w - bias G x y tr j| ≤ R j := by
    refine local_bound hc (fun i => (abs_nonneg _).trans (hy i)) (hr _ hb) ?_ j
    intro i hi
    exact (abs_sub _ _).trans (le_sub_iff_add_le.mp (hw i hi))
  have hm := h (-v) (fun i hi => by simpa only [map_neg,abs_neg] using hv i hi)
    (fun i => by simpa only [map_neg,abs_neg] using ha i)
  rw [map_neg] at hm
  exact balance (h _ hv ha) hm

theorem trade (hc : Accurate A G e U tr R) (hr : Room G U x a)
    (ha : 0 < a) (hb : ∀ j, R j < a) (hy : ∀ i, |offset A x y i| ≤ e i)
    (hv : Invisible A (slack A e x y) (used y tr) v) (j : Fin 8) :
    |G j v| + |bias G x y tr j| ≤ R j := by
  refine room_bound hc hr hy hv (trap ha star ?_ hv) j
  intro w hw hn i
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans_lt
    ((room_bound hc hr hy hw hn i).trans_lt (hb i))

theorem exact_trade (hc : Accurate A G e U tr R) (hr : Room G U x a)
    (ha : 0 < a) (hb : ∀ j, R j < a) (he : ∀ i, 0 ≤ e i)
    (hv : Invisible A e (used (Exact A x) tr) v) (j : Fin 8) :
    |G j v| + |bias G x (Exact A x) tr j| ≤ R j := by
  refine trade hc hr ha hb (fun i => ?_) ?_ j
  · simpa [offset,Exact] using he i
  simpa [slack,offset,Exact,Invisible] using hv

end Kasumi.Impact.Port.Adaptive
#print axioms Kasumi.Impact.Port.Adaptive.star
#print axioms Kasumi.Impact.Port.Adaptive.room_bound
#print axioms Kasumi.Impact.Port.Adaptive.trade
#print axioms Kasumi.Impact.Port.Adaptive.exact_trade
