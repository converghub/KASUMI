import WallLedgerReach
import WallLedgerContrast

/-! The two marginal extreme values, and every extreme linear
combination, have matching projectors. A spare direction is needed for
filling the whole disk above, never for these extrema. -/

noncomputable section
namespace Kasumi.WallLedger
open Kasumi.PressureWork

variable {E : Type*} [Fintype E] (w h k : Vec E)

theorem reaches_bound (hw : ∀ i, 0 < w i) {t : ℝ} (ht : t^2 = sqN w h * sqN w k) :
    ∃ Z : Split w, 2*bil w (Z.L h) k - bil w h k = t := by
  by_cases hn : k=0
  · subst k
    rw [sq_origin,mul_zero] at ht
    have h₀ : t = 0 := by nlinarith only [ht]
    exact ⟨beam w h hw,by simp [h₀]⟩
  have hk := (sq_pos _ _ hw hn).ne'
  let z := t / sqN w k
  have h₁ : z * sqN w k = t := div_mul_cancel₀ _ hk
  have h₂ : z^2 * sqN w k = sqN w h := by
    rw [show z=t/sqN w k from rfl,div_pow,ht];field_simp;ring
  let r := (1/2:ℝ) • (h+z • k)
  have hr : sqN w r = bil w r h := by
    unfold r
    rw [sq_scale,bil_sq,h₂,map_smul,LinearMap.smul_apply,smul_eq_mul,map_add,
      LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,commute w k h,sqN]
    ring
  refine ⟨beam w r hw,?_⟩
  rw [realizes w h r hw hr]
  unfold r
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,map_add,LinearMap.add_apply,
    map_smul,LinearMap.smul_apply,smul_eq_mul]
  change 2*((1/2:ℝ)*(bil w h k+z*sqN w k))-bil w h k=t
  rw [h₁]
  ring

def centered (α β x y : ℝ) :=
  2*(α*x+β*y) - (α*sqN w h + β*bil w h k)

theorem center_form (Z : Split w) (α β : ℝ) :
    centered w h k α β (bil w (Z.L h) h) (bil w (Z.L h) k) =
      2*bil w (Z.L h) (α • h + β • k) - bil w h (α • h + β • k) := by
  simp only [centered,sqN,map_add,map_smul,smul_eq_mul]

theorem relaxed_support (hw : ∀ i, 0 < w i) (α β : ℝ) {x y : ℝ}
    (hz : reaches w h k x y) :
    (centered w h k α β x y)^2 ≤ sqN w h * sqN w (α • h + β • k) := by
  rcases hz with ⟨Z,rfl,rfl⟩
  rw [center_form]
  exact (hits w h _ hw (show reaches w h (α • h+β • k)
    (bil w (Z.L h) h) (bil w (Z.L h) (α • h+β • k)) from ⟨Z,rfl,rfl⟩)).2.2.1

theorem sharp_support (hw : ∀ i, 0 < w i) (α β : ℝ) {t : ℝ}
    (ht : t^2 = sqN w h * sqN w (α • h + β • k)) :
    ∃ x y : ℝ, reaches w h k x y ∧ centered w h k α β x y = t := by
  obtain ⟨Z,hZ⟩ := reaches_bound w h _ hw ht
  exact ⟨bil w (Z.L h) h,bil w (Z.L h) k,⟨Z,rfl,rfl⟩,(center_form w h k Z α β).trans hZ⟩

theorem optimal_width (hw : ∀ i, 0 < w i) (α β lo hi : ℝ)
    (valid : ∀ x y, reaches w h k x y → lo ≤ α*x + β*y ∧ α*x + β*y ≤ hi) :
    Real.sqrt (sqN w h * sqN w (α • h + β • k)) ≤ hi-lo := by
  have nn : ∀ i, 0 ≤ w i := fun i => (hw i).le
  have hz := Real.sq_sqrt (mul_nonneg (sq_nonnegative h nn)
    (sq_nonnegative (α • h+β • k) nn))
  obtain ⟨x,y,h₁,h₂⟩ := sharp_support w h k hw α β hz
  obtain ⟨u,v,h₃,h₄⟩ := sharp_support w h k hw α β ((neg_sq _).trans hz)
  unfold centered at h₂ h₄
  linarith only [h₂,h₄,(valid _ _ h₁).2,(valid _ _ h₃).1]

end Kasumi.WallLedger

#print axioms Kasumi.WallLedger.reaches_bound
#print axioms Kasumi.WallLedger.center_form
#print axioms Kasumi.WallLedger.relaxed_support
#print axioms Kasumi.WallLedger.sharp_support
#print axioms Kasumi.WallLedger.optimal_width
