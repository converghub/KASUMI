import SimplexSorted

/-! Integration of compressed face nets. Off-face labels disappear and
all active sorted coefficients have identical integral weights. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {d n p : ℕ}

def netSum (f : Side (Fin d)) (h : Row d p → ℤ) := ∑ w ∈ faceRows f p, h w
def netLow (f : Side (Fin d)) (h : Row d p → ℤ) := max 0 (-netSum f h)
def netHigh (f : Side (Fin d)) (h : Row d p → ℤ) := netSum f (negControls h)

theorem net_symmetric (c σ : ℤ) (h : Row d p → ℤ) : RowSymmetric (traceNet c σ h) :=
  fun _ _ hm => trace_symmetric _ _ _ hm

theorem neg_symmetric {h : Row d p → ℤ} (hh : RowSymmetric h) : RowSymmetric (negControls h) :=
  fun v w hv => by rw [negControls,negControls,hh v w hv]

theorem factorial_weight (hd : 0 < d) (w : Row d (d+1)) (f : Side (Fin d))
    (hf : ∀ i, w i ≠ f) :
    facetUnits f (labelCount w) = multiplicity w := by
  rw [facetUnits,if_pos ((count_zero w f).mpr hf),count_total,multiplicity_factorial]
  simp only [Fintype.card_fin,show d-1+(d+1)=2*d by omega,
    Nat.div_self (Nat.factorial_pos _),one_mul,labelCount]

theorem sorted_integrand (hd : 0 < d) (f : Side (Fin d))
    {h : Row d (d+1) → ℤ} (hh : RowSymmetric h) (w : Row d (d+1)) :
    (∑ v ∈ orbitWords w, h v * facetUnits f (labelCount v)) =
      if ∀ i, w i ≠ f then (Nat.factorial (d+1):ℤ)*h w else 0 := by
  have hv (v : Row d (d+1)) (hm : v ∈ orbitWords w) :
      h v * facetUnits f (labelCount v) = h w * facetUnits f (labelCount w) := by
    rw [hh _ _ hm,ordered_count hm]
  rw [sum_congr rfl hv,sum_const,nsmul_eq_mul]
  split
  · next hf =>
    rw [factorial_weight hd w f hf]
    have hc : (multiplicity w : ℤ) * (orbitWords w).card = Nat.factorial (d+1) := by
      rw [← Nat.cast_mul,multiplicity_exact,Fintype.card_fin]
    rw [← hc]
    ring
  · next hf =>
    push_neg at hf
    rw [omitted_words f w hf]
    simp

theorem compressed (hd : 0 < d) (f : Side (Fin d)) {h : Row d (d+1) → ℤ}
    (hh : RowSymmetric h) :
    traceUnits f h = (Nat.factorial (d+1) : ℤ)*netSum f h := by
  rw [traceUnits,sum_sorted,netSum,mul_sum,faceRows,sum_filter]
  exact sum_congr rfl fun w _ => sorted_integrand hd f hh w

variable [Nonempty (Fin d)] {R : Rule (Fin d) n} {f : Side (Fin d)}

theorem row_factor (R : Rule (Fin d) n) (hn : d+2 ≤ n) (f : Side (Fin d)) :
    fact (2*d) = (faceRows f (d+1)).card * fact (d-1) * fact (d+1) := by
  let h : Row d (d+1) → ℤ := fun _ => 1
  have hd : 0 < d := Fin.pos_iff_nonempty.mpr inferInstance
  have hi := trace_integral R (by simpa using hn) (by simp) f h
  have he : traceBlend h = fun _ => 1 := by
    funext x
    simpa [traceBlend,h] using trace_unity (A := Fin (d+1)) x
  rw [he,normalizedFace,LinearMap.smul_apply,smul_eq_mul,rule_const,mul_one,
    compressed hd f (h := h) (fun _ _ _ => rfl),Int.cast_mul,Int.cast_natCast,Fintype.card_fin] at hi
  have hs : (netSum f h : ℝ) = (faceRows f (d+1)).card := by simp [netSum,h]
  rw [hs] at hi
  change _ = fact (d+1)*_ at hi
  rw [(div_eq_iff (fact_nonzero _)).mp hi]
  ring

theorem compressed_bounds {L : Scalar (Fin d) → ℝ} (hL : SideMeasure R f L) (hn : d+2 ≤ n)
    {h : Row d (d+1) → ℤ} (hh : RowSymmetric h)
    {s : ℝ} (hs : 0 < s) (q : Scalar (Fin d)) (he : ∀ x, OnFace f x → traceBlend h x = s*q x) :
    (netLow f h : ℝ) ≤ (faceRows f (d+1)).card * fact (d-1) * s * L (negativePart q) ∧
    (faceRows f (d+1)).card * fact (d-1) * s * L (negativePart q) ≤ netHigh f h := by
  have hd : 0 < d := Fin.pos_iff_nonempty.mpr inferInstance
  have hi := scaled_inward hL (by simpa using hn) (by simp) h hs q he
  rw [lowUnits,highUnits,compressed hd _ hh,compressed hd _ (neg_symmetric hh),
    Int.cast_max,Int.cast_zero,Int.cast_neg,Int.cast_mul,Int.cast_mul,Int.cast_natCast,
    Fintype.card_fin,row_factor R hn f] at hi
  have la : fact (d+1) * (netLow f h : ℝ) =
      max 0 (-(fact (d+1)*(netSum f h : ℝ))) := by
    rw [netLow,Int.cast_max,Int.cast_zero,Int.cast_neg,mul_max_of_nonneg _ _ (fact_pos _).le,
      mul_zero,mul_neg]
  have hb : fact (d+1) * ((faceRows f (d+1)).card * fact (d-1) * s * L (negativePart q)) =
      (faceRows f (d+1)).card * fact (d-1) * fact (d+1) * s * L (negativePart q) := by ring
  constructor
  · apply le_of_mul_le_mul_left _ (fact_pos (d+1))
    rw [la,hb]
    exact hi.1
  · apply le_of_mul_le_mul_left _ (fact_pos (d+1))
    rw [hb]
    exact hi.2

end Kasumi.Simplex

#print axioms Kasumi.Simplex.net_symmetric
#print axioms Kasumi.Simplex.neg_symmetric
#print axioms Kasumi.Simplex.factorial_weight
#print axioms Kasumi.Simplex.sorted_integrand
#print axioms Kasumi.Simplex.compressed
#print axioms Kasumi.Simplex.row_factor
#print axioms Kasumi.Simplex.compressed_bounds
