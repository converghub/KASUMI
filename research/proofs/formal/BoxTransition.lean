import BoxDirectional

/-! Only a pressure interval strictly straddling the half-response point can cause a penalty. A data set straddling it need not incur a penalty. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

variable {l v : ℝ}


variable (H : Range P a b) (hi : inside l v P) (hl : 1<l) (hv : l≤v)


def critical : ℝ := 4*Real.sqrt 2-3

theorem crossing : 1<critical ∧ slope critical=1/2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hn := Real.sqrt_nonneg 2
  unfold slope critical
  rw [sub_add_cancel,mul_pow,h]
  exact ⟨by nlinarith only [h,hn],by norm_num⟩

theorem critical_eq (hl : 1<l) (hv : l≤v) :
    1<Ratio l v ↔ l<critical ∧ critical<v := by
  have he (x : ℝ) (hx : 1<x) :
      (slope x<1/2 ↔ x<critical) ∧ (1/2<slope x ↔ critical<x) := by
    rw [←crossing.2]
    exact ⟨⟨fun hh => lt_of_not_ge fun h => not_le.mpr hh
      (convex_heat.increasing critical crossing.1 _ h),slope_mono hx⟩,
      ⟨fun hh => lt_of_not_ge fun h => not_le.mpr hh (convex_heat.increasing x hx _ h),
       slope_mono crossing.1⟩⟩
  rw [Ratio,lt_max_iff,or_iff_right (lt_irrefl _),←(he l hl).1,←(he v (hl.trans_le hv)).2]
  have ht : 1<2*(1+Speed l v)/3 ↔ (1:ℝ)/2<Speed l v := by constructor <;> intro h <;> linarith only [h]
  rw [ht,Speed,lt_min_iff]
  exact ⟨fun ⟨h₁,h₂⟩ => ⟨by linarith only [h₂],h₁⟩,
    fun ⟨h₁,h₂⟩ => ⟨h₂,by linarith only [h₁]⟩⟩

include H hi hl hv
theorem precise : worst P a b≤Ratio l v*free (envelope P a b) := by
  have hh := projections H hi hl
  have h₁ := price_nonneg (profile H)
  have h₂ : b-a≤2*free (envelope P a b) := (free_bounds (envelope P a b)).1
  have hp : 0<Speed l v := lt_min (strict_slope (hl.trans_le hv)).1 (sub_pos.mpr (strict_slope hl).2)
  have hf := mul_le_mul_of_nonneg_left h₂ hp.le
  have hm := mul_le_mul_of_nonneg_right (price_bounds l v).2 h₁
  rw [worst,coherent,max_le_iff,max_le_iff,div_le_iff₀ (by norm_num : (0:ℝ)<2+1),
    div_le_iff₀ (by norm_num : (0:ℝ)<2+1)]
  exact ⟨le_mul_of_one_le_left h₁ (price_bounds _ _).1,
    by linarith only [hh.1,hf,hm],by linarith only [hh.2,hf,hm]⟩

theorem no_loss (he : v≤critical ∨ critical≤l) :
    worst P a b=free (envelope P a b) := by
  have hh : Ratio l v≤1 := le_of_not_gt (fun h => by
    obtain ⟨h₁,h₂⟩ := (critical_eq hl hv).mp h
    rcases he with he|he <;> linarith only [he,h₁,h₂])
  have hu := precise H hi hl hv
  rw [hh.antisymm (price_bounds l v).1,one_mul] at hu
  exact hu.antisymm (price_one H).1

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.crossing
#print axioms Kasumi.PressureBox.critical_eq
#print axioms Kasumi.PressureBox.precise
#print axioms Kasumi.PressureBox.no_loss
