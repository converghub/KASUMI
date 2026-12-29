import ImpactLedger
import ImpactEntropy
import ImpactSecondTraces

noncomputable section
namespace Kasumi.Impact.Film.Second
open Coupled Wedge MeasureTheory

/-! The second law on the same film as the five heating measures.
The Eulerian volume flux is mass times specific entropy plus heat
flux divided by temperature. The two strip tests agree only at the
joint. Positive production occurs on shock fronts, in each bulk
mechanism and on the slip plane. -/

variable (d : Setup) {S : Stack} (w : Window S) (φ : Bool → Scalar)

theorem interface_pos (i : Bool) (ho : S.Oriented) (hn : Nonexpanding S)
    (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hc : Joined φ)
    (hφ : ∀ j z, 0 ≤ φ j z) (hd : Detects w φ) : 0 < interfaceProduction d w i φ := by
  rw [←trace_sum d w i φ hc,run_slip,run_slip]
  have h (b : Bool) (z : X) : 0 ≤ (φ b ∘ lip b) z := hφ b _
  have ha : 0 < halfOn d (φ false ∘ lip false) w.start 0 (waiting w) := by
    simp only [waiting,support,halfOn,zero_add,add_zero]
    exact mul_pos (share_pos d S.liquid) (area_pos w φ (hp false) (hφ false) hd)
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ha
      (half_nonneg d (crossing_valid d w) (h false)))
      (half_nonneg d (coupled_valid d w ho hn) (h false)))
    (add_nonneg (add_nonneg (half_nonneg d (waiting_valid d w) (h true))
      (half_nonneg d (crossing_valid d w) (h true)))
      (half_nonneg d (coupled_valid d w ho hn) (h true)))

variable (ho : S.Oriented) (hn : Nonexpanding S) (ht : d.start ≤ w.start)
include ho hn ht

theorem positive (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hc : Joined φ)
    (hφ : ∀ j z, 0 ≤ φ j z) (hd : Detects w φ) :
    ∀ k, 0 < entries d w φ k := by
  have h (b : Bool) := fronts_pos w b φ (hp b).continuous (hφ b) hd
  have g (i : Bool) := interface_pos d w φ i ho hn hp hc hφ hd
  have e (c : Fin 4) := component_pos d w c φ ho hn ht hp hφ hd
  intro k
  fin_cases k
  · exact mul_pos zero_lt_two (add_pos (h false) (h true))
  · exact e 0
  · exact e 1
  · exact e 3
  · exact add_pos (g false) (g true)
  exact e 2

theorem entropy_budget (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hc : Joined φ) :
    testing d w φ + ∑ k, entries d w φ k =
      last d w φ - first d w φ + outside d w φ := by
  rw [sum_entries d w φ ho hn ht hp,balance d w φ ho hn ht hp hc]

theorem physical (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hc : Joined φ) (hs : InteriorTest w φ) :
    (∀ j i, IntegrableOn (work (φ j) (flux d w j i)) w.box volume ∧
      IntegrableOn (fun z => φ j z * rate d w j i z) w.box volume) ∧
    four (fun j i => ∫ z in w.box, ∑ k, flux d w j i k z * dx k (φ j) z) +
      (four (fun j i => ∫ z in w.box, φ j z * rate d w j i z) +
        2 * both (fun j => w.gasProduction (φ j) + w.liquidProduction (scaled j (φ j))) +
        both (fun i => interfaceProduction d w i φ)) = 0 :=
  ⟨fun j i => integrable d w j i ho hn ht (hp j),interior_balance d w φ ho hn ht hp hc hs⟩

theorem inequality (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hc : Joined φ)
    (hs : InteriorTest w φ) (hφ : ∀ j z, 0 ≤ φ j z) :
    four (fun j i => ∫ z in w.box, ∑ k, flux d w j i k z * dx k (φ j) z) ≤ 0 := by
  obtain ⟨hv,hf,hj⟩ := nonnegative d w φ ho hn ht hc hφ
  exact (le_add_of_nonneg_right (add_nonneg (add_nonneg hv hf) hj)).trans_eq
    (interior_balance d w φ ho hn ht hp hc hs)

theorem strict_entropy :
    (∀ k, 0 < entries d w (probe w) k) ∧
    four (fun j i => ∫ z in w.box, ∑ k, flux d w j i k z * dx k (probe w j) z) < 0 := by
  have h := positive d w (probe w) ho hn ht (probe_smooth w) (probe_join w)
    (probe_nonneg w) (probe_detects w)
  have e := interior_balance d w (probe w) ho hn ht (probe_smooth w)
    (probe_join w) (probe_boundary w)
  rw [←sum_entries d w (probe w) ho hn ht (probe_smooth w)] at e
  have p := Finset.sum_pos (s := Finset.univ) (fun k _ => h k) Finset.univ_nonempty
  exact ⟨h,(lt_add_of_pos_right _ p).trans_eq e⟩

theorem caloric_and_entropy :
    Balance.Closed (ledger d w) ∧ (∀ k, 0 < Balance.heats (ledger d w) k) ∧
    last d w ones - first d w ones + outside d w ones = ∑ k, entries d w ones k ∧
    ∀ k, 0 < entries d w ones k := by
  refine ⟨five d w ho hn,strictly_positive d w ho hn,?_,
    positive d w ones ho hn ht (fun _ => contDiff_const) (fun _ => rfl)
      (fun _ _ => zero_le_one) (unit_detects w)⟩
  rw [unit_budget d w ho hn ht,sum_entries d w ones ho hn ht (fun _ => contDiff_const)]

end Kasumi.Impact.Film.Second
#print axioms Kasumi.Impact.Film.Second.interface_pos
#print axioms Kasumi.Impact.Film.Second.positive
#print axioms Kasumi.Impact.Film.Second.entropy_budget
#print axioms Kasumi.Impact.Film.Second.physical
#print axioms Kasumi.Impact.Film.Second.inequality
#print axioms Kasumi.Impact.Film.Second.strict_entropy
#print axioms Kasumi.Impact.Film.Second.caloric_and_entropy
