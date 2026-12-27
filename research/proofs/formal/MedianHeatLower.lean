import MedianHeatPhysical

/-! The whole history and all raw readings agree on the two extreme trains. Their shock difference forces the claimed error for every rule. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
open Kasumi.BuriedFV
variable {A : Range} {J : List ℝ} {S T : Train A}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

theorem joint_match (A : Range) (hq : q∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1) :
    Matches 2 (embed A (high q b) (high_valid hq hb))
      (embed A (low q b) (low_valid hq hb)) := by
  intro i hi
  interval_cases i <;> simp [embed,high,low,powers,testSum,inflate] <;> ring

theorem forced (ha : A.lo<A.hi) (hs : Schedule A J) (hq : q∈Icc (0:ℝ) 1)
    (hb : b∈Icc (0:ℝ) 1) (he : q≤2*d)
    (h : Lobe.solves D g y₀ α L hL A 2 J d r) :
    amplitude A.lo A.hi J.sum*span (ratio A.lo A.hi) q b≤2*r := by
  let X := embed A (high q b) (high_valid hq hb)
  let Y := embed A (low q b) (low_valid hq hb)
  have hx : Lobe.units X=high q b := embedded ha _
  have hy : Lobe.units Y=low q b := embedded ha _
  have hX : X.points.length=3 := rfl
  have hY : Y.points.length=3 := rfl
  have hm : history D g y₀ α L hL X 2=history D g y₀ α L hL Y 2 :=
    same_information D g y₀ α L hL (joint_match A hq hb) (by decide)
  obtain ⟨h₁,h₂⟩ := common_reports hq hb he
  obtain ⟨Z,hZ⟩ := h
  have hu := (hZ X (reports q b) hX (by rwa [hx])).shock
  have hv := (hZ Y (reports q b) hY (by rwa [hy])).shock
  simp only [exactTerms] at hu hv
  rw [hm,shock_formula D g y₀ α L hL ha hX (allowed_time hs),hx,(witness_powers q b).1,
    shockAt] at hu
  rw [shock_formula D g y₀ α L hL ha hY (allowed_time hs),hy,shockAt] at hv
  rw [←witness_gap]
  linarith only [(abs_le.mp hu).2,(abs_le.mp hv).1]

theorem lower (ha : A.lo<A.hi) (hs : Schedule A J) (hd : 0≤d)
    (h : Lobe.solves D g y₀ α L hL A 2 J d r) :
    risk A.lo A.hi J.sum d≤r := by
  obtain ⟨h₀,h₁,h₂⟩ := reach_bounds hd
  have hh : reach d∈Icc (0:ℝ) (1/2) := ⟨h₀,h₁⟩
  have hw := root_range hh (split_root (ratio_pos ha) hh)
  rw [risk,error,peak]
  linarith only [forced D g y₀ α L hL ha hs (unit_of_half hh) hw h₂ h]

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.joint_match
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.forced
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.lower
