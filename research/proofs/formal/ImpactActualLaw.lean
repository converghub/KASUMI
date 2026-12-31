import ImpactActual

/-! Entropy and simultaneous detection, on exactly the same box and
with exactly the same tests as the mechanical and thermal currents. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (φ : Bool → Scalar)
  (h : S.Oriented) (ht : d.start ≤ w.start)
include h ht

theorem second (hp : ∀ r, ContDiff ℝ 1 (φ r)) (hc : Joined φ) (hs : OuterZero w φ) :
    IntegrableOn (entropy d w φ) w.box volume ∧
    (∫ p in w.box, entropy d w φ p) + ∑ l, production d w φ l = 0 := by
  have hu := Release.Second.outer_test w hs
  unfold production entropy field
  split
  · rename_i hn
    exact ⟨(Release.Second.pairing_integral d w φ h hn ht hp).1,
      Release.Second.measured_balance d w φ h hn ht hp hc hu⟩
  rename_i hn
  have he := le_of_not_gt hn
  have k := Release.Second.four_integral w
    (fun r i => work (φ r) (Second.flux d w r i))
    (fun r i => (Second.integrable d w r i h he ht (hp r)).1)
  refine ⟨k.1,?_⟩
  change (∫ p in w.box, four fun r i => work (φ r) (Second.flux d w r i) p) + _ = _
  rw [k.2,Second.sum_entries d w φ h he ht hp]
  exact Second.interior_balance d w φ h he ht hp hc hu

theorem second_nonneg (hc : Joined φ) (hφ : ∀ r p, 0 ≤ φ r p) :
    ∀ l, 0 ≤ production d w φ l := by
  unfold production
  split
  · exact Release.Second.entries_nonneg d w φ h (by assumption) ht hc hφ
  exact Second.entries_nonneg d w φ h (le_of_not_gt (by assumption)) ht hc hφ

theorem entropy_inequality (hp : ∀ r, ContDiff ℝ 1 (φ r)) (hc : Joined φ)
    (hs : OuterZero w φ) (hφ : ∀ r p, 0 ≤ φ r p) :
    (∫ p in w.box, entropy d w φ p) ≤ 0 :=
  (le_add_of_nonneg_right (Finset.sum_nonneg
    (fun l _ => second_nonneg d w φ h ht hc hφ l))).trans_eq (second d w φ h ht hp hc hs).2

theorem strict :
    (∀ l, 0 < heating d w (probe w) l) ∧
    (∀ l, 0 < production d w (probe w) l) ∧
    (∫ p in w.box, entropy d w (probe w) p) < 0 := by
  have e := (second d w (probe w) h ht (probe_smooth w) (probe_joined w) (probe_zero w)).2
  suffices a : (∀ l, 0 < heating d w (probe w) l) ∧ (∀ l, 0 < production d w (probe w) l) by
    have q := Finset.sum_pos (s := Finset.univ) (fun l _ => a.2 l) Finset.univ_nonempty
    exact ⟨a.1,a.2,(lt_add_of_pos_right _ q).trans_eq e⟩
  rw [heating_eq,production]
  split
  · rename_i hn
    have g := Release.Second.mechanical_probe d w h hn ht
    exact ⟨g.1,g.2.1⟩
  rename_i hn
  exact ⟨Film.probe_detects d w h (le_of_not_gt hn),
    Second.positive d w (probe w) h (le_of_not_gt hn) ht (probe_smooth w) (probe_joined w)
      (probe_nonneg w) (Release.Second.mechanical_detects w)⟩

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.second
#print axioms Kasumi.Impact.Solution.second_nonneg
#print axioms Kasumi.Impact.Solution.entropy_inequality
#print axioms Kasumi.Impact.Solution.strict
