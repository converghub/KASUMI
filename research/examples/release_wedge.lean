import release_solution

/-! On a material interval strictly between the two solid fronts,
the entire stretch field is known for each branch. The minimax L¹
error for one prediction on this interval is attained by a constant. -/
noncomputable section
namespace Kasumi.Release
open Kasumi.Transmission Set MeasureTheory

def strainAt (b : Branch) (g t X : ℝ) := stretch (atLabel t X gasState (pattern b g))

theorem wedge {g t X : ℝ} (b : Branch) (hg : g ≤ -1) (ht : t ∈ Ioc (0:ℝ) 1)
    (hX : X ∈ Ioc (2.04*t) (2.06*t)) : strainAt b g t X = b.val := by
  obtain ⟨_,hb,_,hr,hl⟩ := wave_speeds b
  have h : 0 < X := by linarith only [ht.1,hX.1]
  have h₀ : point (surface g) t < X := by
    simp only [surface,point,contact,zero_mul,add_zero]
    linarith only [hg,h]
  have h₁ : point (back b) t < X := by
    rw [point,show (back b).origin = 0 from rfl,zero_add]
    exact (mul_neg_of_neg_of_pos hb ht.1).trans h
  have h₂ : point (interface b) t < X := by simpa [point,interface,contact] using h
  have h₃ : point (retreat b) t < X := by
    rw [point,show (retreat b).origin = 0 from rfl,zero_add]
    exact (mul_lt_mul_of_pos_right hr ht.1).trans hX.1
  have hj : stretch (retreat b).r = b.val :=
    recovered ⟨by linarith only [(zone b).1],by linarith only [(zone b).2]⟩
  simp only [strainAt,pattern,atLabel,if_pos h₀,if_pos h₁,if_pos h₂,if_pos h₃]
  unfold tailWaves
  split
  · exact hj
  · next hn =>
    have hh : X ≤ point (leading b) t := by
      rw [point,show (leading b).origin = 0 from rfl,zero_add]
      exact hX.2.trans (mul_le_mul_of_nonneg_right (hl hn).le ht.1.le)
    rwa [atLabel,if_neg (not_lt_of_ge hh)]

def discrepancy (b : Branch) (g t : ℝ) (v : ℝ → ℝ) :=
  ∫ X in Ioc (2.04*t) (2.06*t), |v X - strainAt b g t X|

theorem wedge_integral {g t : ℝ} (hg : g ≤ -1) (ht : t ∈ Ioc (0:ℝ) 1)
    (b : Branch) (v : ℝ → ℝ) :
    discrepancy b g t v = ∫ X in Ioc (2.04*t) (2.06*t), |v X - b.val| := by
  apply setIntegral_congr_fun measurableSet_Ioc
  intro X hX
  dsimp only
  rw [wedge b hg ht hX]

theorem worst_case {g t : ℝ} (hg : g ≤ -1) (ht : t ∈ Ioc (0:ℝ) 1)
    {v : ℝ → ℝ} (hv : IntegrableOn v (Ioc (2.04*t) (2.06*t))) {y : ℝ}
    (hy : y ∈ Icc 0.6 0.601) :
    (x-y)*0.01*t ≤ max (discrepancy direct g t v) (discrepancy (split y hy) g t v) := by
  rw [wedge_integral hg ht,wedge_integral hg ht]
  have hc (a : ℝ) : IntegrableOn (fun _ : ℝ => a) (Ioc (2.04*t) (2.06*t)) := by
    simp [integrableOn_const]
  have h₁ : IntegrableOn (fun X => |v X - x|) (Ioc (2.04*t) (2.06*t)) := (hv.sub (hc x)).abs
  have h₂ : IntegrableOn (fun X => |v X - y|) (Ioc (2.04*t) (2.06*t)) := (hv.sub (hc y)).abs
  have h : (∫ _ in Ioc (2.04*t) (2.06*t), x-y) ≤
      ∫ X in Ioc (2.04*t) (2.06*t), |v X - x| + |v X - y| := by
    apply integral_mono (hc (x-y)) (h₁.add h₂)
    intro X
    exact show x-y ≤ |v X - x| + |v X - y| by
      linarith only [neg_le_abs (v X - x),le_abs_self (v X - y)]
  rw [integral_add h₁ h₂,setIntegral_const,Real.volume_real_Ioc,
    max_eq_left (by linarith only [ht.1]),smul_eq_mul] at h
  change _ ≤ max (∫ X in Ioc (2.04*t) (2.06*t), |v X - x|)
    (∫ X in Ioc (2.04*t) (2.06*t), |v X - y|)
  rcases le_total (∫ X in Ioc (2.04*t) (2.06*t), |v X - x|)
    (∫ X in Ioc (2.04*t) (2.06*t), |v X - y|) with hh|hh
  · rw [max_eq_right hh]; linarith only [h,hh]
  · rw [max_eq_left hh]; linarith only [h,hh]

theorem midpoint {g t : ℝ} (hg : g ≤ -1) (ht : t ∈ Ioc (0:ℝ) 1) (b : Branch) :
    discrepancy b g t (fun _ => 0.64) ≤ 0.0008*t := by
  have hh : |0.64 - b.val| ≤ 0.04 :=
    abs_le.mpr ⟨by linarith only [(zone b).2],by linarith only [(zone b).1]⟩
  rw [wedge_integral hg ht,setIntegral_const,Real.volume_real_Ioc,
    max_eq_left (by linarith only [ht.1]),smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hh ht.1.le]

theorem minimax {g t : ℝ} (hg : g ≤ -1) (ht : t ∈ Ioc (0:ℝ) 1) :
    IsLeast {r : ℝ | ∃ v : ℝ → ℝ, IntegrableOn v (Ioc (2.04*t) (2.06*t)) ∧
      ∀ b : Branch, discrepancy b g t v ≤ r} (0.0008*t) := by
  refine ⟨⟨fun _ => 0.64,by simp [integrableOn_const],midpoint hg ht⟩,?_⟩
  rintro r ⟨v,hv,hr⟩
  have hy : (0.6:ℝ) ∈ Icc 0.6 0.601 := by norm_num
  have h := (worst_case hg ht hv hy).trans (max_le (hr _) (hr _))
  unfold x at h
  linarith only [h]

end Kasumi.Release
end
#print axioms Kasumi.Release.wedge
#print axioms Kasumi.Release.wedge_integral
#print axioms Kasumi.Release.worst_case
#print axioms Kasumi.Release.midpoint
#print axioms Kasumi.Release.minimax
