import ImpactBlockingCalibration

/-! Exact error for each rectangular calibration budget. Five auxiliary
sites can be necessary with both errors bounded and nonzero, even when
the budget strictly improves on no measurement at all. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Five
open Quadratic Set Receipt

open Removal Robust

variable {x y u h B : ℝ} {N : Set Quote} {g : Quote → ℝ}

def rectangle (a b : ℝ) : Set Quote := {z | |z.1| ≤ a ∧ |z.2| ≤ b}

theorem convex_rectangle (a b : ℝ) : Convex ℝ (rectangle a b) := by
  intro x hx y hy u v hu hv huv
  have hh {c r s : ℝ} (h1 : |r| ≤ c) (h2 : |s| ≤ c) : |u*r+v*s| ≤ c := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv]
    exact (add_le_add (mul_le_mul_of_nonneg_left h1 hu) (mul_le_mul_of_nonneg_left h2 hv)).trans
      (by rw [← add_mul,huv,one_mul])
  exact ⟨hh hx.1 hy.1,hh hx.2 hy.2⟩

theorem calibration {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Calibrated (rectangle a b) (min a (1/4)) := by
  have hh : 0 ≤ min a (1/4) := le_min ha (by norm_num)
  have he : |min a (1/4)| ≤ a := by rw [abs_of_nonneg hh]; exact min_le_left _ _
  refine ⟨⟨he,by simpa using hb⟩,⟨by simpa only [abs_neg] using he,by simpa using hb⟩,?_⟩
  rcases le_total a (1/4) with h1|h1
  · exact Or.inr (fun z hz => by rw [min_eq_left h1]; exact hz.1)
  exact Or.inl (min_eq_right h1)

theorem possible : Possible 1 (A r).τ (A l).s 0 0 A := by
  have he := (positive_iff audited hidden (by decide) (by decide) full_check).mpr (by decide)
  rw [show value 2 2 = 1 by norm_num [value],show value 2 0 = 0 by norm_num [value]] at he
  exact he

theorem calibrated_cost (hh : 0 ≤ h) (hh' : h ≤ 1/4) (hn : Calibrated N h) (hc : Convex ℝ N) :
    costOf 1 (A r).τ (A l).s 0 0 A N = radiusAt h := by
  letI : Nonempty (Fin data.length) := ⟨l⟩
  have h0 : target A l r ∉ range (site ∘ A) := by rw [target_eq]; exact unit_hidden
  have he := (heat_best one_pos le_rfl le_rfl h0 possible ⟨_,hn.1⟩ hc).2
  have hf := (calibrated hh hh' hn).2
  exact le_antisymm ((he _).mp ((hf _).mpr le_rfl)) ((hf _).mp ((he _).mpr le_rfl))

theorem curve {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    costOf 1 (A r).τ (A l).s 0 0 A (rectangle a b) = radiusAt (min a (1/4)) :=
  calibrated_cost (le_min ha (by norm_num)) (min_le_right _ _) (calibration ha hb)
    (convex_rectangle _ _)

theorem unmeasured :
    costOf 1 (A r).τ (A l).s 0 0 A univ = 17/16 := by
  rw [calibrated_cost (h := 1/4) (by norm_num) le_rfl
    ⟨mem_univ _,mem_univ _,Or.inl rfl⟩ convex_univ]
  norm_num [radiusAt]

def instrument := rectangle (1/50) (1/4)

theorem measured : costOf 1 (A r).τ (A l).s 0 0 A instrument = 631/625 := by
  rw [instrument,curve (by norm_num) (by norm_num)]
  norm_num [radiusAt,min_eq_left]

theorem critical_noise (k : Fin 5) :
    Removal.offset (bottom k) (top k) ∈ instrument ∧
    Removal.offset (top k) (bottom k) ∈ instrument := by
  fin_cases k <;> norm_num [instrument,rectangle,Removal.offset,prices,value,top,bottom,lo,abs_le]

theorem critical_deletion (f : Fin 4 → Fin 7) (B : ℝ)
    (h : ∃ g, NoisyHeat 1 0 0 (A ∘ withEnds l r f) 0 1 instrument g B) : 101/100 ≤ B := by
  obtain ⟨k,hk⟩ := absent (f := f)
  obtain ⟨hx,hy⟩ := reduced_check k
  have hh := conflict (f := f) (B := B) (by decide) audited hx hy hk
    (by fin_cases k <;> decide) (by fin_cases k <;> decide)
    (common_report (critical_noise k)) (by rw [show value 2 2 = 1 by norm_num [value]]; exact h)
  rw [gap] at hh
  linarith

theorem binding_sharp :
    Compressive A l r ∧ Convex ℝ instrument ∧
    costOf 1 (A r).τ (A l).s 0 0 A instrument < costOf 1 (A r).τ (A l).s 0 0 A univ ∧
    (∀ B, (∃ g, NoisyHeat 1 0 0 A l r instrument g B) ↔ 631/625 ≤ B) ∧
    ∀ f : Fin 4 → Fin 7, ¬ ∃ g, NoisyHeat 1 0 0 (A ∘ withEnds l r f) 0 1 instrument g (631/625) := by
  letI : Nonempty (Fin data.length) := ⟨l⟩
  have hn : target A l r ∉ range (site ∘ A) := by rw [target_eq]; exact unit_hidden
  have he : instrument.Nonempty := ⟨0,by norm_num [instrument,rectangle]⟩
  have hc : Convex ℝ instrument := convex_rectangle _ _
  refine ⟨compresses,hc,by rw [unmeasured,measured]; norm_num,?_,fun f hf => ?_⟩
  · rw [← measured]
    exact (heat_best one_pos le_rfl le_rfl hn possible he hc).2
  have hh := critical_deletion f _ hf
  norm_num at hh

end Kasumi.Impact.Envelope.Blocking.Five
#print axioms Kasumi.Impact.Envelope.Blocking.Five.convex_rectangle
#print axioms Kasumi.Impact.Envelope.Blocking.Five.calibration
#print axioms Kasumi.Impact.Envelope.Blocking.Five.possible
#print axioms Kasumi.Impact.Envelope.Blocking.Five.calibrated_cost
#print axioms Kasumi.Impact.Envelope.Blocking.Five.curve
#print axioms Kasumi.Impact.Envelope.Blocking.Five.unmeasured
#print axioms Kasumi.Impact.Envelope.Blocking.Five.measured
#print axioms Kasumi.Impact.Envelope.Blocking.Five.critical_noise
#print axioms Kasumi.Impact.Envelope.Blocking.Five.critical_deletion
#print axioms Kasumi.Impact.Envelope.Blocking.Five.binding_sharp
