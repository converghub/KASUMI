import MedianHeatPlan

/-! For every positive physical error allowance the least passing dyadic exponent exists and is attained exactly. All coarser exponents fail even with the entire vector of readings. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
open Transfer.Compact.Packet
variable (I : Input 0) (hi : I.ok=true) (ht : 0<I.time)
variable {E : ℚ}

def dyadic (hi : I.ok=true) (E : ℚ) (j : ℕ) := pass I hi (quantum j) E
include ht hi

theorem eventual_precision (he : 0<E) : ∃ i, ∀ j, dyadic I hi E j=true ↔ i≤j := by
  let A := domain I hi
  let c := ratio A.lo A.hi
  let t := amplitude A.lo A.hi I.time
  have hc : 0<c := ratio_pos (open_domain I hi)
  have hp : 0<t := div_pos (mul_pos (by norm_num) (Rat.cast_pos.mpr ht))
    (sub_pos.mpr (open_domain I hi))
  have hk := kernel_pos hc hc (le_refl (0:ℝ))
  have hv : ∃ j, dyadic I hi E j=true := by
    obtain ⟨j,hj⟩ := fine (div_pos (Rat.cast_pos (K:=ℝ) |>.mpr he) (mul_pos hp hk))
    rw [le_div_iff₀ (mul_pos hp hk)] at hj
    have hd := Rat.cast_nonneg (K:=ℝ) |>.mpr (quantum_pos j).le
    obtain ⟨h₀,h₁,h₂⟩ := reach_bounds hd
    have hu := (linear_bound hc ⟨h₀,h₁⟩).trans (mul_le_mul_of_nonneg_right h₂ hk.le)
    refine ⟨j,(pass_spec I hi ht (quantum_pos j).le).mpr ?_⟩
    change t*(peak c (reach (quantum j:ℝ))/2)≤(E:ℝ)
    linarith only [hj,mul_le_mul_of_nonneg_left hu hp.le]
  refine ⟨Nat.find hv,fun j => ⟨Nat.find_min' hv,fun hj => ?_⟩⟩
  apply (pass_spec I hi ht (quantum_pos j).le).mpr
  have h₁ := (pass_spec I hi ht (quantum_pos _).le).mp (Nat.find_spec hv)
  exact (risk_order (open_domain I hi) (Rat.cast_nonneg.mpr ht.le)
    (Rat.cast_nonneg.mpr (quantum_pos j).le) (Rat.cast_le.mpr (finer hj))).trans h₁

def exponent (hi : I.ok=true) (ht : 0<I.time) (E : ℚ) (he : 0<E) :=
  minimal (dyadic I hi E) (stop (eventual_precision I hi ht he))

theorem exponent_exact (he : 0<E) (j : ℕ) :
    pass I hi (quantum j) E=true ↔ exponent I hi ht E he≤j :=
  minimum (eventual_precision I hi ht he) (stop (eventual_precision I hi ht he)) j

theorem selected (he : 0<E) : pass I hi (quantum (exponent I hi ht E he)) E=true :=
  (exponent_exact I hi ht he _).mpr le_rfl

open Kasumi.BuriedFV
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
  {J : List ℝ}

theorem optimal_design (he : 0<E) (hs : Schedule (domain I hi) J)
    (hJ : (I.time:ℝ)=J.sum) (j : ℕ) :
    (Lobe.solves D g y₀ α L hL (domain I hi) 2 J (quantum j) E ↔
      exponent I hi ht E he≤j) ∧
    (sixMedian D g y₀ α L hL (domain I hi) J (quantum j) E ↔
      exponent I hi ht E he≤j) := by
  obtain ⟨hr,hm⟩ := decision I hi ht D g y₀ α L hL (E:=E) (quantum_pos j).le hs hJ
  exact ⟨hr.symm.trans (exponent_exact I hi ht he j),
    hm.symm.trans (exponent_exact I hi ht he j)⟩

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.eventual_precision
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.exponent_exact
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.selected
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.optimal_design
