import ImpactEntropicFilm

/-! One test of total entropy production, or the corresponding weak
volume integral. The sharp threshold includes the case where the two
closed noise intervals just touch. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Coupled Film Echo

def total (d : Setup) (φ : Bool → Scalar) : Statistic :=
  fun _ u => ∑ i, Solution.production d u φ i

def weakReading (d : Setup) (φ : Bool → Scalar) : Statistic :=
  fun _ u => ∫ z in u.box, Solution.entropy d u φ z

def separation (o : Shot) (a b : Fluid) (start : ℝ) (φ : Bool → Scalar) :=
  |incidentWeight o start φ| * |b.production o.d - a.production o.d|

variable {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}
  {d : Setup} {φ : Bool → Scalar} {ε E : ℝ}

theorem total_gap (q : Aligned d o a b u v) (he : S.arrive = T.arrive) (φ : Bool → Scalar) :
    total d φ T v - total d φ S u =
      incidentWeight o u.start φ * (b.production o.d-a.production o.d) := by
  have p := q.downstream_iff.mpr he
  rw [total,total,←Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · exact p.entropy_gap q.shared q.first q.second q.gas q.other d φ
  intro i _ hi
  exact sub_eq_zero.mpr (p.entropy_nonshock q.shared d φ i hi).symm

theorem weak_gap (q : Aligned d o a b u v) (he : S.arrive = T.arrive)
    (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hj : Joined φ) (hz : OuterZero u φ) :
    weakReading d φ S u - weakReading d φ T v =
      incidentWeight o u.start φ * (b.production o.d-a.production o.d) := by
  have h₁ := (laws d u q.oriented q.thermal).entropy φ hp hj hz
  have h₂ := (laws d v q.stable (q.thermal.trans_eq q.shared.start)).entropy φ hp hj
    ((q.shared.test φ).mp hz)
  rw [←total_gap q he φ,weakReading,weakReading,total,total]
  linarith only [h₁,h₂]

theorem weak_equivalent (q : Aligned d o a b u v) (he : S.arrive = T.arrive) :
    (∀ ψ : Bool → Scalar, (∀ j, ContDiff ℝ 1 (ψ j)) → Joined ψ → OuterZero u ψ →
      weakReading d ψ S u = weakReading d ψ T v) ↔
    Solution.production d u = Solution.production d v := by
  rw [full_test q he]
  constructor
  · intro h
    have e := weak_gap q he (probe_smooth u) (probe_joined u) (probe_zero u)
    rw [h _ (probe_smooth u) (probe_joined u) (probe_zero u),sub_self,eq_comm,
      mul_eq_zero,or_iff_right (positive_weight q.first q.gas u).ne',sub_eq_zero] at e
    exact e.symm
  intro h ψ hp hj hz
  rw [←sub_eq_zero,weak_gap q he hp hj hz,h,sub_self,mul_zero]

theorem separation_total (q : Aligned d o a b u v) (he : S.arrive = T.arrive)
    (φ : Bool → Scalar) : |total d φ S u - total d φ T v| = separation o a b u.start φ := by
  rw [abs_sub_comm,total_gap q he φ,abs_mul,separation]

theorem separation_weak (q : Aligned d o a b u v) (he : S.arrive = T.arrive)
    (hp : ∀ j, ContDiff ℝ 1 (φ j)) (hj : Joined φ) (hz : OuterZero u φ) :
    |weakReading d φ S u - weakReading d φ T v| = separation o a b u.start φ := by
  rw [weak_gap q he hp hj hz,abs_mul,separation]

variable (q : PairedFilm d o a b u v)
include q

theorem separation_zero (φ : Bool → Scalar) :
    separation o a b u.start φ = 0 ↔
      incidentWeight o u.start φ = 0 ∨ halfWidth o = critical a.g.exponent q.twin.order := by
  rw [separation,mul_eq_zero,abs_eq_zero,abs_eq_zero,sub_eq_zero,eq_comm (a := b.production o.d),
    (production_order q.twin.first q.twin.second q.twin.order).2.1]

theorem minimax_heat (φ ψ : Bool → Scalar) (hε : 0 ≤ ε) :
    (∃ Q, fiveGuarantee d o a u (total d φ) ψ ε E Q) ↔
      (if 2*ε < separation o a b u.start φ then 0
       else |incidentWeight o u.start ψ| * (b.heat o.d-a.heat o.d)/2) ≤ E := by
  rw [q.five_radius _ ψ hε,separation_total q.aligned q.observed.arrive φ]

theorem entropy_threshold (φ : Bool → Scalar) (hε : 0 ≤ ε) :
    ((∃ Q, identifiesRun d o a u (total d φ) ε Q) ↔ 2*ε < separation o a b u.start φ) ∧
    ((∃ Q, fiveGuarantee d o a u (total d φ) ones ε 0 Q) ↔
      2*ε < separation o a b u.start φ) := by
  rw [q.choose_iff,separation_total q.aligned q.observed.arrive φ,minimax_heat q φ ones hε]
  refine ⟨Iff.rfl,?_⟩
  split
  · exact iff_of_true le_rfl (by assumption)
  have hp : 0 < |incidentWeight o u.start ones| := by
    rw [weight_one o u.early]
    exact abs_pos.mpr (mul_pos (by norm_num) (neg_pos.mpr u.early)).ne'
  exact iff_of_false (not_le.mpr (half_pos (mul_pos hp (sub_pos.mpr
    (q.twin.first.heat_strict q.twin.second q.twin.order))))) (by assumption)

theorem exact_entropy (φ : Bool → Scalar) :
    (∃ Q, identifiesRun d o a u (total d φ) 0 Q) ↔
      incidentWeight o u.start φ ≠ 0 ∧ halfWidth o ≠ critical a.g.exponent q.twin.order := by
  have h : 0 ≤ separation o a b u.start φ := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [(entropy_threshold q φ le_rfl).1,mul_zero,lt_iff_le_and_ne,and_iff_right h,
    ne_comm,ne_eq,separation_zero q,not_or]

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.total_gap
#print axioms Kasumi.Impact.Entropic.weak_gap
#print axioms Kasumi.Impact.Entropic.weak_equivalent
#print axioms Kasumi.Impact.Entropic.separation_total
#print axioms Kasumi.Impact.Entropic.separation_weak
#print axioms Kasumi.Impact.Entropic.separation_zero
#print axioms Kasumi.Impact.Entropic.minimax_heat
#print axioms Kasumi.Impact.Entropic.entropy_threshold
#print axioms Kasumi.Impact.Entropic.exact_entropy
