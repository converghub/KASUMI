import ImpactBlockingProfileFive

/-! Closed-form calibration curve. Let h be the pressure uncertainty clipped
at one quarter. The sharp error is 1+h/2−h² and the compensated slope shrinks
linearly to zero. The temperature error can have any magnitude. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Five
open Quadratic Set Receipt

open Removal Robust

variable {x y u h B : ℝ} {N : Set Quote} {g : Quote → ℝ}

def rule (h : ℝ) (s : Quote) := 300-h^2-(1/2-2*h)*(s.1-10)
def radiusAt (h : ℝ) := 1+h/2-h^2

def Calibrated (N : Set Quote) (h : ℝ) :=
  (h,0) ∈ N ∧ (-h,0) ∈ N ∧ (h = 1/4 ∨ ∀ z ∈ N, |z.1| ≤ h)

theorem upper (hh : 0 ≤ h) (hh' : h ≤ 1/4) (hn : Calibrated N h) :
    NoisyHeat 1 0 0 A l r N (rule h) (radiusAt h) := by
  intro F hF hr z hz
  rw [dissipation,(hr r).1,right_eq,target_eq,rule,Prod.fst_add,abs_le,radiusAt]
  rw [target_eq] at hF
  let s := observe F (pair 10 0)
  have he := observed_rows one_pos unit_hidden hF hr
  have he' : atPrice (s.1-10) (s.2-10) = s := by simp [atPrice]
  rw [← show atPrice (s.1-10) (s.2-10) = observe F (pair 10 0) from he'] at he
  obtain ⟨h1,h2⟩ := supporting he hh hh'
  unfold s at h1 h2
  rcases hn.2.2 with h0|h0
  · rw [h0] at h1 h2 ⊢
    constructor <;> linarith
  have hk : 0 ≤ 1/2-2*h := by linarith
  obtain ⟨hl,hu⟩ := abs_le.mp (h0 z hz)
  constructor
  · linarith only [h2,mul_le_mul_of_nonneg_left hl hk]
  linarith only [h1,mul_le_mul_of_nonneg_left hu hk]

theorem extremes (hg : NoisyHeat 1 0 0 A l r N g B) (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    {z : Quote} (hz : z ∈ N) :
    upperAt x-B ≤ 300-g (atPrice x 0 + z) ∧ 300-g (atPrice x 0 + z) ≤ lowerAt x+B := by
  apply (interval_error (interval hx hx')).mp
  intro u hu
  letI : Nonempty (Fin data.length) := ⟨l⟩
  obtain ⟨F,hF,hr⟩ := tight_table one_pos unit_data
  obtain ⟨G,hG,hf,he,hs⟩ := prescribe one_pos le_rfl le_rfl hF hr ((profile hx hx').mpr hu)
  have h1 := reads_fits hr hf
  have h2 := hg G (by rw [target_eq]; exact hG) h1 z hz
  rw [dissipation,(h1 r).1,right_eq,target_eq,he,hs,abs_le] at h2
  exact abs_le.mpr ⟨by linarith only [h2.2],by linarith only [h2.1]⟩

theorem lower (hh : 0 ≤ h) (hh' : h ≤ 1/4) (hn : Calibrated N h)
    (hg : NoisyHeat 1 0 0 A l r N g B) : radiusAt h ≤ B := by
  have h1 := (extremes hg (x := 0) le_rfl (by norm_num) hn.1).2
  have h2 := (extremes hg (x := 2*h) (by positivity) (by linarith) hn.2.1).1
  have he : atPrice (2*h) 0 + (-h,0) = atPrice 0 0 + (h,0) := by
    apply Prod.ext
    · simp only [atPrice,Prod.fst_add]
      ring
    rfl
  rw [he,upperAt] at h2
  rw [lowerAt] at h1
  unfold radiusAt
  linarith only [h1,h2]

theorem calibrated (hh : 0 ≤ h) (hh' : h ≤ 1/4) (hn : Calibrated N h) :
    NoisyHeat 1 0 0 A l r N (rule h) (radiusAt h) ∧
    ∀ B, (∃ g, NoisyHeat 1 0 0 A l r N g B) ↔ radiusAt h ≤ B := by
  have hg := upper hh hh' hn
  refine ⟨hg,fun B => ⟨fun ⟨_,hf⟩ => lower hh hh' hn hf,?_⟩⟩
  exact fun he => ⟨rule h,fun F hF hr z hz => (hg F hF hr z hz).trans he⟩

end Kasumi.Impact.Envelope.Blocking.Five
#print axioms Kasumi.Impact.Envelope.Blocking.Five.upper
#print axioms Kasumi.Impact.Envelope.Blocking.Five.extremes
#print axioms Kasumi.Impact.Envelope.Blocking.Five.lower
#print axioms Kasumi.Impact.Envelope.Blocking.Five.calibrated
