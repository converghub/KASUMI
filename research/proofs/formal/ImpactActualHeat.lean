import ImpactActualLaw

/-! Local positivity of each heating functional holds for every
nonnegative joined test, including tests supported in the release. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (φ : Bool → Scalar)

theorem bulk_nonneg (g : Mixture Bool → Scalar) (hφ : ∀ r p, 0 ≤ φ r p)
    (h : ∀ r p, p ∈ w.box → 0 ≤ g (pair d w r p) p) :
    0 ≤ ∫ p in w.box, tested d w φ g p := by
  apply integral_nonneg_of_ae
  filter_upwards [Second.box_ae w] with p hp
  exact add_nonneg (mul_nonneg (hφ false p) (h false p hp))
    (mul_nonneg (hφ true p) (h true p hp))

theorem joint_nonneg (h : S.Oriented) (hφ : ∀ r p, 0 ≤ φ r p) :
    0 ≤ slip d w φ := by
  have h₀ := add_nonneg (slip_nonneg (waiting_valid d w) (hφ false))
    (slip_nonneg (crossing_valid d w) (hφ false))
  rw [slip]
  split
  · rename_i hn
    exact add_nonneg h₀ (add_nonneg (slip_nonneg (Release.before_valid d w hn) (hφ false))
      (slip_nonneg (Release.ahead_valid d w h) (hφ false)))
  rename_i hn
  exact add_nonneg h₀ (slip_nonneg (coupled_valid d w h (le_of_not_gt hn)) (hφ false))

theorem heat_nonneg (h : S.Oriented) (hφ : ∀ r p, 0 ≤ φ r p) :
    ∀ l, 0 ≤ heating d w φ l := by
  have q (r : Bool) (p : X) (hp : p ∈ w.box) :=
    mixture_rate (local_solution d w r false p h hp).1
  intro l
  fin_cases l
  · exact mul_nonneg zero_le_two (add_nonneg (w.heat_nonneg _ h (hφ false))
      (w.heat_nonneg _ h (hφ true)))
  · exact bulk_nonneg d w φ drag hφ (fun r p hp => (q r p hp).2.1)
  · exact bulk_nonneg d w φ (fun m => loss m false) hφ (fun r p hp => (q r p hp).2.2.1)
  · exact bulk_nonneg d w φ (fun m => loss m true) hφ (fun r p hp => (q r p hp).2.2.2)
  exact joint_nonneg d w φ h hφ

theorem mechanical (h : S.Oriented) (hp : ∀ r, ContDiff ℝ 1 (φ r))
    (hc : Joined φ) (hs : OuterZero w φ) :
    (∫ p in w.box, pairing d w φ .density p) = 0 ∧
    (∀ l, (∫ p in w.box, pairing d w φ (.impulse l) p) = 0) ∧
    (∫ p in w.box, pairing d w φ .energy p) = 0 ∧
    (∫ p in w.box, pairing d w φ .caloric p) +
      (∫ p in w.box, compression d w φ p) + surface d w φ +
      ∑ l, heating d w φ l = 0 := by
  have q (j : Channel) := (balance d w φ h j hp hc hs).2
  refine ⟨?_,fun l => ?_,?_,?_⟩
  · simpa only [Channel.weight,zero_mul,add_zero] using q .density
  · simpa only [Channel.weight,zero_mul,add_zero] using q (.impulse l)
  · simpa only [Channel.weight,zero_mul,add_zero] using q .energy
  simpa only [Channel.weight,one_mul,add_assoc] using q .caloric

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.bulk_nonneg
#print axioms Kasumi.Impact.Solution.joint_nonneg
#print axioms Kasumi.Impact.Solution.heat_nonneg
#print axioms Kasumi.Impact.Solution.mechanical
