import WindowDesign

/-! Exact synthesis has an arithmetic obstruction. The denominator of
3w-w³ is the cube of the denominator of w, including integral widths. -/
namespace Kasumi.Window
open RawRank Condition Condition.RealCenter
variable {w k : ℚ}

theorem cubic_den (w : ℚ) :
    (3*w-w^3).den=w.den^3 := by
  let v := 3*w-w^3
  have hc : (3*w).den ∣ w.den := by
    have ht := Rat.mul_den_dvd 3 w
    rwa [show (3:ℚ).den=1 by rfl,one_mul] at ht
  have hp : v.den ∣ w.den^3 := by
    have ht := Rat.add_den_dvd_lcm (3*w) (-(w^3))
    rw [Rat.neg_den,Rat.den_pow,←sub_eq_add_neg] at ht
    exact ht.trans (Nat.lcm_dvd (hc.trans (dvd_pow_self _ (by decide : (3:ℕ)≠0))) dvd_rfl)
  have ht := Rat.add_den_dvd_lcm (3*w) (-v)
  rw [show 3*w + -v=w^3 by unfold v; ring,Rat.den_pow,Rat.neg_den] at ht
  have hu : w.den^3 ∣ w.den*v.den :=
    ht.trans (Nat.lcm_dvd (hc.trans (dvd_mul_right _ _)) (dvd_mul_left _ _))
  rw [show w.den^3=w.den*(w.den^2) by ring] at hu
  have he := Nat.dvd_of_mul_dvd_mul_left w.den_pos hu
  have hh : w.den ∣ v.den := (dvd_pow_self w.den (by decide : (2:ℕ)≠0)).trans he
  exact Nat.dvd_antisymm hp (ht.trans (Nat.lcm_dvd (hc.trans hh) dvd_rfl))

theorem cubic_required (hw : 1≤w) (hk : 1<k) (hf : factor w=k) :
    (gap k).den=w.den^3 := by
  rw [←(factor_gap hw hk).mp hf,cubic_den]

theorem midpoint_forbidden (hw : 1≤w) : factor w≠3/2 := by
  intro h
  have he := cubic_required hw (by norm_num) h
  let z : ℚ := ⟨164,163,by decide,by decide⟩
  have hv : RealCenter.gap (3/2)=z := by
    rw [← Rat.num_div_den z]
    change RealCenter.gap (3/2)=((164:ℤ):ℚ)/((163:ℕ):ℚ)
    norm_num [RealCenter.gap]
  have hmid : (RealCenter.gap (3/2)).den=163 := by rw [hv]
  rw [hmid] at he
  rcases le_or_gt w.den 5 with ha|ha
  · have hb := Nat.pow_le_pow_left ha 3
    omega
  have hb := Nat.pow_le_pow_left (show 6≤w.den by omega) 3
  omega


open Buried Buried.Hermite PressureScan
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

theorem missing_observation :
    ∃ f : Device, f.degree=6 ∧ f.time=0 ∧ f.origin=5 ∧ f.error=6 ∧
      ∀ w∈Set.Icc (1:ℚ) 2,
        FromRaw (a:=pairRange) D g y₀ α tripleData (nested w) ≠
          MeasuredPrefix D g y₀ α tripleData [f] := by
  obtain ⟨f,hd,ht,ho,he,h⟩ := every_factor D g y₀ α (fun _ => 0) (fun _ => le_rfl)
    (by norm_num : (3/2:ℚ)∈Set.Icc 1 2)
  refine ⟨f,hd,ht,ho,he,?_⟩
  intro w hw hmatch
  have hp (K : ℝ) : (factor w:ℝ)*(2/2205)≤K ↔ ((3/2:ℚ):ℝ)*(2/2205)≤K := by
    rw [← (factor_price D g y₀ α (fun _ => 0) (fun _ => le_rfl) hw K).2,hmatch,(h K).2]
  have hf : (factor w:ℝ)*(2/2205)=((3/2:ℚ):ℝ)*(2/2205) :=
    le_antisymm ((hp _).mpr le_rfl) ((hp _).mp le_rfl)
  have hr := mul_right_cancel₀ (by norm_num : (2/2205:ℝ)≠0) hf
  exact midpoint_forbidden hw.1 (Rat.cast_injective (α:=ℝ) hr)

end Kasumi.Window
#print axioms Kasumi.Window.cubic_den
#print axioms Kasumi.Window.cubic_required
#print axioms Kasumi.Window.midpoint_forbidden
#print axioms Kasumi.Window.missing_observation
