import OpticEstimate

/-! A shared interval plus coefficient table eliminates fresh certificate searches for all clear cases. The old complete decision procedure resolves a tie or overlap. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}
variable {v r : ℝ}
open PressureScan
variable {b δ τ R : ℚ}
open Transfer.Compact.Packet
variable (I : Input 0) (R₀ : ℚ)
variable {σ η : ℚ} {o : Ordering}
variable {hi : I.ok=true} {p : ℚ} {Z : ℚ × ℚ}
variable (h : Trial (domain I hi) (I.n+2) I.B I.D I.time R₀ v)

def scaled (N k C : ℕ) (x : ℚ) := C*(x/4)^k/(2*N)
def byDegree (N k : ℕ) (A : ℕ → ℕ) (x : ℚ) :=
  memo (k+1) (fun i => scaled N i (A i) x)

theorem scaled_to_real (N i : ℕ) (p : ℚ) :
    (scaled N i (coefficient N i) p:ℝ)=allowance N i p := by
  simp [scaled,allowance,visibility]

theorem allow_more (N i : ℕ) (hx : 0≤x) (h : x≤y) : allowance N i x≤allowance N i y :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0≤x/4) (div_le_div_of_nonneg_right h (by norm_num)) _)
    (Nat.cast_nonneg _)) (by positivity)

def shortcut (k m : ℕ) : Held (ℕ → ℚ → Bool) :=
  let u := bounds I R₀ m
  let A := aliases (I.n+2) k
  let l := byDegree (I.n+2) k A.get u.1
  let r := byDegree (I.n+2) k A.get u.2
  ⟨fun i e => if i<I.n+2 ∨ e<0 then goes I R₀ i e
    else if e≤l.get i then true else if r.get i<e then false else goes I R₀ i e,k+1⟩

include h
theorem same (k m : ℕ) : (shortcut I R₀ k m).get=goes I R₀ := by
  funext i e
  simp only [shortcut,byDegree,aliases_eq (by omega : 0<I.n+2),memo_eq]
  split
  · rfl
  rename_i hg
  obtain ⟨hi',he⟩ := not_or.mp hg
  have hu := goes_allow h (not_lt.mp hi') (not_lt.mp he)
  have hc := coverage I R₀ h m
  have hp := (relative_width h.left h.right).1
  split
  · rename_i hl
    symm
    apply hu.mpr
    exact (Rat.cast_le.mpr hl).trans ((scaled_to_real ..).trans_le (allow_more _ _
      (Rat.cast_nonneg.mpr hc.low) hc.near))
  split
  · rename_i hr
    symm
    apply Bool.eq_false_iff.mpr
    intro hh
    exact not_lt.mpr ((hu.mp hh).trans ((allow_more _ _ hp.le hc.far).trans_eq
      (scaled_to_real ..).symm)) (Rat.cast_lt.mpr hr)
  rfl

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.scaled_to_real
#print axioms Kasumi.Buried.Moment.Higher.Optic.allow_more
#print axioms Kasumi.Buried.Moment.Higher.Optic.same
