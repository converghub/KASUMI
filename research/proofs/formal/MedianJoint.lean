import MedianHistory

/-! The six-output estimator for the prescribed shock train now needs only one noisy median in addition to the history. The final transfer remains an existence assertion. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Median
open Set Optic
variable {l t r d u v w x y z a b c s q h B : ℝ} {m j i : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}

open Transfer PressureScan Kasumi.BuriedFV
variable {A : Range} {J : List ℝ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

def sixMedian (A : Range) (J : List ℝ) (d r : ℝ) :=
  ∃ Z : History A 2 → ℝ → Components, ∀ (S : Train A) v, Carries d (Lobe.units S) v →
    Within r (exactTerms D α L hL g y₀ S J) (Z (history D g y₀ α L hL S 2) v)

theorem apply_list (h : sixMedian D g y₀ α L hL A J d r) :
    Lobe.solves D g y₀ α L hL A 2 J d r := by
  obtain ⟨Z,hZ⟩ := h
  refine ⟨fun H V => Z H (middleOf V),fun S V hn he => ?_⟩
  exact hZ S _ (compress (by simpa [Lobe.units] using hn) he)

theorem transfer (ha : A.lo<A.hi) (hs : Schedule A J) (hd : 0≤d)
    (hb : radius d≤B) (hr : oneRadius A 3 3 0 B J.sum≤r) :
    sixMedian D g y₀ α L hL A J d r := by
  have hm : Noise (box (Lobe.margin A 3 3 B)) := box_noise fun _ =>
    tolerance_nn _ _ le_rfl (sub_nonneg.mpr ha.le) ((cost_nonneg hd).trans hb)
  have hf : ∀ i, Probe A 3 (Lobe.sense A 3 3 i) := fun _ =>
    sensor _ _ (sub_le_self _ le_rfl)
  have ht : ∀ i : Unit, 0≤(fun _ => (0:ℝ)) i := fun _ => le_rfl
  obtain ⟨Z,hZ⟩ := (Higher.joint D g y₀ α L hL ha (by decide) hf hm ht hs (r:=r)).mpr hr
  refine ⟨fun H v => Z H (single (Lobe.output A 3 3 (3*readHistory H d v))),?_⟩
  intro S v he
  have hl : S.points.length=3 := by simpa [Lobe.units] using he.1
  refine hZ S _ _ ⟨hl,rfl,?_⟩
  rw [physical D g y₀ α _ S ht]
  apply Lobe.report ha (by decide)
  have hv := (history_bound D g y₀ α L hL S he).trans hb
  rw [abs_le] at hv ⊢
  norm_num
  constructor <;> linarith only [hv.1,hv.2]

theorem six (hs : Schedule A J) (ht : 0<J.sum) (hv : Admits A v) (hy : v<A.hi)
    (hd : 0≤d) (hc : radius d≤FiniteWidth.CubicWindow.target (percent A v)) :
    sixMedian D g y₀ α L hL A J d (rateGoal A 3 J.sum v) := by
  have hx := div_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr A.valid)
  have hb : 0≤Lobe.budget 3 (percent A v) := by unfold Lobe.budget percent;positivity
  refine transfer D g y₀ α L hL (hv.1.trans_lt hy) hs hd hc ?_
  rw [FiniteWidth.CubicWindow.target_cost]
  exact (Lobe.rule (by decide) hb ht hv hy).mpr le_rfl

end Kasumi.Buried.Moment.Higher.Median
#print axioms Kasumi.Buried.Moment.Higher.Median.apply_list
#print axioms Kasumi.Buried.Moment.Higher.Median.transfer
#print axioms Kasumi.Buried.Moment.Higher.Median.six
