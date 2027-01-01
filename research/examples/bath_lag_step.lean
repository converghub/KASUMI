import bath_amplification

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open Kasumi.Release

variable {P D g : ℝ → ℝ} {s t a b : ℝ}

theorem grows_on (h : ∀ z ∈ Icc s t, HasDerivAt D (g z) z)
    (hn : ∀ z ∈ Icc s t, 0 ≤ g z) : MonotoneOn D (Icc s t) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun z hz => (h z hz).continuousAt.continuousWithinAt)
    (fun z hz => (h z (interior_subset hz)).differentiableAt.differentiableWithinAt) ?_
  intro z hz
  rw [(h z (interior_subset hz)).deriv]
  exact hn z (interior_subset hz)

theorem twice_lower (hst : s ≤ t) (hp : ∀ z ∈ Icc s t, HasDerivAt P (D z) z)
    (hd : ∀ z ∈ Icc s t, HasDerivAt D (g z) z) (ha : ∀ z ∈ Icc s t, a ≤ g z) :
    D s + (t-s)*a ≤ D t ∧
      P s + (t-s)*D s + ((t-s)^2/2)*a ≤ P t := by
  have hs : s ∈ Icc s t := ⟨le_rfl,hst⟩
  have ht : t ∈ Icc s t := ⟨hst,le_rfl⟩
  have h₁ : MonotoneOn (fun z => D z - (z-s)*a) (Icc s t) := by
    apply grows_on (g := fun z => g z-a) _ (fun z hz => sub_nonneg.mpr (ha z hz))
    intro z hz
    simpa only [one_mul] using (hd z hz).sub (((hasDerivAt_id' z).sub_const s).mul_const a)
  have lower (z : ℝ) (hz : z ∈ Icc s t) : D s + (z-s)*a ≤ D z := by
    have h := h₁ hs hz hz.1
    dsimp only at h
    linarith only [h]
  have h₂ : MonotoneOn (fun z => P z - (z-s)*D s - ((z-s)^2/2)*a) (Icc s t) := by
    apply grows_on (g := fun z => D z-D s-(z-s)*a) _ (fun z hz => by dsimp only; linarith only [lower z hz])
    intro z hz
    have hr := (hasDerivAt_id' z).sub_const s
    convert ((hp z hz).sub (hr.mul_const (D s))).sub
      (((hr.pow 2).div_const 2).mul_const a) using 1
    ring
  have h := h₂ hs ht hst
  dsimp only at h
  exact ⟨lower t ht,by linarith only [h]⟩

/-- A single derivative enclosure updates both D and its integral B.
Apply also to the difference of two such systems. -/
theorem clock_step (hst : s ≤ t) (hp : ∀ z ∈ Icc s t, HasDerivAt P (D z) z)
    (hd : ∀ z ∈ Icc s t, HasDerivAt D (g z) z) (hg : ∀ z ∈ Icc s t, g z ∈ Icc a b) :
    D t ∈ Icc (D s + (t-s)*a) (D s + (t-s)*b) ∧
    P t ∈ Icc (P s + (t-s)*D s + ((t-s)^2/2)*a)
      (P s + (t-s)*D s + ((t-s)^2/2)*b) := by
  have h₁ := twice_lower hst hp hd (fun z hz => (hg z hz).1)
  have h₂ := twice_lower (P := fun z => -P z) (D := fun z => -D z) (g := fun z => -g z)
    (a := -b) hst (fun z hz => (hp z hz).neg) (fun z hz => (hd z hz).neg)
    (fun z hz => neg_le_neg (hg z hz).2)
  dsimp only at h₂
  exact ⟨⟨h₁.1,by linarith only [h₂.1]⟩,h₁.2,by linarith only [h₂.2]⟩

theorem gap_deriv {k : ℝ → ℝ} (hk : Continuous k) (t : ℝ) :
    let E := fun z => lag (fun _ => 1/32) z - lag k z
    HasDerivAt E (2*(k t-1/32)*lag k t-E t/16) t := by
  convert (lag_deriv (k := fun _ => 1/32) continuous_const t).sub (lag_deriv hk t) using 1
  ring

end Kasumi.Bath
end
#print axioms Kasumi.Bath.grows_on
#print axioms Kasumi.Bath.twice_lower
#print axioms Kasumi.Bath.clock_step
#print axioms Kasumi.Bath.gap_deriv
