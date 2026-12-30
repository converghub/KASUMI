import ImpactReleaseLawVolume
import ImpactReleaseLawDetect
import ImpactReleaseField

/-! Second law for the reflected liquid rarefaction. The same
Eulerian field supports the caloric balance, the entropy budget
with arbitrary exterior data and a strict interior test. The six
contributions are shocks, drag, liquid viscosity, solid viscosity,
slip and conduction. The reflected liquid edges carry no shock. -/
noncomputable section
namespace Kasumi.Impact.Film.Release.Second
open Coupled Wedge MeasureTheory
open Kasumi.Impact.Film.Second (InteriorTest Detects scaled returnShock unit_detects)

variable (d : Setup) {S : Stack} (w : Window S) (φ : Bool → Scalar)

theorem no_return_shock (hn : Expanding S) (b : Bool) (ψ : Scalar) :
    returnShock w b ψ = 0 := by
  rw [returnShock,(S.water.entropy_release S.load (le_of_lt hn)).2,mul_zero]

variable (ho : S.Oriented) (hn : Expanding S) (ht : d.start ≤ w.start)
include ho hn ht

theorem entropy_budget (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hc : Joined φ) :
    testing d w φ + ∑ k, entries d w φ k =
      last d w φ - first d w φ + outside d w φ := by
  rw [sum_entries d w φ ho hn ht hp,balance d w φ ho hn ht hp hc]

theorem physical (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hc : Joined φ) (hs : InteriorTest w φ) :
    (∀ j i, IntegrableOn (work (φ j) (flux d w j i)) w.box MeasureTheory.volume ∧
      IntegrableOn (fun z => φ j z * rate d w j i z) w.box MeasureTheory.volume) ∧
    four (fun j i => ∫ z in w.box, ∑ k, flux d w j i k z * dx k (φ j) z) +
      (four (fun j i => ∫ z in w.box, φ j z * rate d w j i z) +
        2 * both (fun j => w.gasProduction (φ j) + w.liquidProduction (scaled j (φ j))) +
        both (fun i => interfaceProduction d w i φ)) = 0 :=
  ⟨fun j i => integrable d w j i ho hn ht (hp j),interior_balance d w φ ho hn ht hp hc hs⟩

theorem inequality (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hc : Joined φ)
    (hs : InteriorTest w φ) (hφ : ∀ j z, 0 ≤ φ j z) :
    four (fun j i => ∫ z in w.box, ∑ k, flux d w j i k z * dx k (φ j) z) ≤ 0 := by
  have h := interior_balance d w φ ho hn ht hp hc hs
  rw [←sum_entries d w φ ho hn ht hp] at h
  exact (le_add_of_nonneg_right
    (Finset.sum_nonneg fun k _ => entries_nonneg d w φ ho hn ht hc hφ k)).trans_eq h

theorem strict_test (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hc : Joined φ)
    (hs : InteriorTest w φ) (hφ : ∀ j z, 0 ≤ φ j z) (hd : Detects w φ) :
    (∀ k, 0 < entries d w φ k) ∧ testing d w φ < 0 := by
  have h := positive d w φ ho hn ht hp hc hφ hd
  have e := interior_balance d w φ ho hn ht hp hc hs
  rw [←sum_entries d w φ ho hn ht hp] at e
  have p := Finset.sum_pos (s := Finset.univ) (fun k _ => h k) Finset.univ_nonempty
  exact ⟨h,(lt_add_of_pos_right _ p).trans_eq e⟩

theorem strict_entropy :
    (∀ k, 0 < entries d w (Film.Second.probe w) k) ∧
    four (fun j i => ∫ z in w.box, ∑ k, flux d w j i k z * dx k (Film.Second.probe w j) z) < 0 :=
  strict_test d w _ ho hn ht (Film.Second.probe_smooth w) (Film.Second.probe_join w)
    (Film.Second.probe_boundary w) (Film.Second.probe_nonneg w) (Film.Second.probe_detects w)

theorem simultaneous (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hc : Joined φ) (hs : OuterZero w φ) :
    (∀ j, (∫ z in w.box, Release.pairing d w j φ z) +
      j.weight * ((∫ z in w.box, bulkWork d w φ z) + frontWork d w φ +
        ∑ i, fieldHeats d w φ i) = 0) ∧
    (∫ z in w.box, pairing d w φ z) + ∑ k, entries d w φ k = 0 :=
  ⟨fun j => Release.measured_balance d w j φ ho hn hp hc hs,
    measured_balance d w φ ho hn ht hp hc (outer_test w hs)⟩

theorem mechanical_probe :
    (∀ i, 0 < fieldHeats d w (probe w) i) ∧
    (∀ k, 0 < entries d w (probe w) k) ∧
    (∫ z in w.box, pairing d w (probe w) z) < 0 ∧
    ∀ b, (0 < ∫ z in fanRegion w, probe w b z * term d b S 0 z) ∧
      (0 < ∫ z in fanRegion w, probe w b z * term d b S 2 z) := by
  rw [(pairing_integral d w _ ho hn ht (probe_smooth w)).2]
  have h := strict_test d w _ ho hn ht (probe_smooth w) (probe_joined w)
    (outer_test w (probe_zero w)) (probe_nonneg w) (mechanical_detects w)
  refine ⟨Release.probe_detects d w ho hn,h.1,h.2,fun b => ?_⟩
  exact ⟨fan_contribution d w b ho hn ht 0 (.inl rfl) (probe_smooth w b)
    (mechanical_detects w),fan_contribution d w b ho hn ht 2 (.inr rfl) (probe_smooth w b)
      (mechanical_detects w)⟩

theorem caloric_and_entropy :
    Balance.Closed (ledger d w) ∧ (∀ k, 0 < Balance.heats (ledger d w) k) ∧
    last d w ones - first d w ones + outside d w ones = ∑ k, entries d w ones k ∧
    ∀ k, 0 < entries d w ones k := by
  refine ⟨five d w ho hn,strictly_positive d w ho hn,?_,
    positive d w ones ho hn ht (fun _ => contDiff_const) (fun _ => rfl)
      (fun _ _ => zero_le_one) (unit_detects w)⟩
  rw [unit_budget d w ho hn ht,sum_entries d w ones ho hn ht (fun _ => contDiff_const)]

end Kasumi.Impact.Film.Release.Second
#print axioms Kasumi.Impact.Film.Release.Second.no_return_shock
#print axioms Kasumi.Impact.Film.Release.Second.entropy_budget
#print axioms Kasumi.Impact.Film.Release.Second.physical
#print axioms Kasumi.Impact.Film.Release.Second.inequality
#print axioms Kasumi.Impact.Film.Release.Second.strict_test
#print axioms Kasumi.Impact.Film.Release.Second.strict_entropy
#print axioms Kasumi.Impact.Film.Release.Second.simultaneous
#print axioms Kasumi.Impact.Film.Release.Second.mechanical_probe
#print axioms Kasumi.Impact.Film.Release.Second.caloric_and_entropy
