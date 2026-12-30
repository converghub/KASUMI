import ImpactEntropicIntervalsPolicy

/-! Exact noise criteria for the five heating channels and for
multiplicative recovery of the isolated incident heating. The
decision rule must work simultaneously on the selected trial class.
No nominal experiment, branch or gas parameter is supplied. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Coupled Film Echo Set

def tested (φ : Bool → Scalar) (i : Fin 5) (m : Trial) :=
  Solution.heating m.d m.u φ i

def isolated (m : Trial) := Solution.heating m.d m.u (early m.u) 0

def fiveRules (D : Set Trial) (X : Trial → ℝ) (φ : Bool → Scalar) (ε E : ℝ)
    (Q : Fin 5 → Rule) :=
  ∀ i, uniformly D X (tested φ i) ε (if i = 0 then E else 0) (Q i)

variable {D : Set Trial} {m n : Trial} {X : Trial → ℝ} {ε E K : ℝ}

theorem observed_gap (h : observed m = observed n) (φ : Bool → Scalar) :
    |tested φ 0 m-tested φ 0 n| =
      |incidentWeight m.o m.u.start φ| * |n.a.heat m.o.d-m.a.heat m.o.d| := by
  have hd : m.d = n.d := congrArg Datum.setup h
  have hr : m.S.arrive = n.S.arrive := congrArg (fun t : Datum => t.capture.arrival) h
  have q := align_data h
  have p := q.downstream_iff.mpr hr
  rw [tested,tested,←hd,abs_sub_comm,p.heat_gap q.shared q.first q.second q.gas q.other,abs_mul]

theorem five_policy (φ : Bool → Scalar) :
    (∃ Q, fiveRules D X φ ε E Q) ↔
      ∀ m n, meets D X ε m n →
        |incidentWeight m.o m.u.start φ| * |n.a.heat m.o.d-m.a.heat m.o.d| ≤ 2*E := by
  have he : (∃ Q, uniformly D X (tested φ 0) ε E Q) ↔
      ∀ m n, meets D X ε m n →
        |incidentWeight m.o m.u.start φ| * |n.a.heat m.o.d-m.a.heat m.o.d| ≤ 2*E := by
    rw [additive_policy]
    exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h =>
      by rw [observed_gap h.2.2.1 φ]
  rw [←he]
  constructor
  · exact fun ⟨Q,h⟩ => ⟨Q 0,h 0⟩
  rintro ⟨Q,h⟩
  refine ⟨fun i => if hi : i = 0 then Q else fun r _ => r.otherHeat φ i hi,fun i => ?_⟩
  by_cases hi : i = 0
  · subst i
    simpa only [dif_pos rfl,if_pos rfl] using h
  simp only [if_neg hi,dif_neg hi]
  intro m _ z _
  change |tested φ i m-tested φ i m| ≤ 0
  rw [sub_self,abs_zero]

theorem isolated_positive (m : Trial) : 0 < isolated m := by
  rw [isolated,early_heat m.fit m.gas]
  exact mul_pos (early_weight m.fit m.gas m.u) (m.a.heat_pos m.o.rise)

theorem isolated_ratio (h : observed m = observed n) (B : ℝ) :
    isolated n ≤ B*isolated m ↔ n.a.heat m.o.d ≤ B*m.a.heat m.o.d := by
  have hd : m.d = n.d := congrArg Datum.setup h
  have q := align_data h
  rw [isolated,isolated,←hd,early_heat q.first q.gas,early_heat q.second q.other,
    ←q.shared.start,←early_same q.shared,mul_left_comm B,
    mul_le_mul_left (early_weight q.first q.gas m.u)]

theorem incident_policy (hk : 0 < K) :
    (∃ Q, factor D X isolated ε K Q) ↔
      ∀ m n, meets D X ε m n → n.a.heat m.o.d ≤ K^2*m.a.heat m.o.d := by
  rw [relative_policy hk]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h =>
    isolated_ratio h.2.2.1 _

theorem distinct_heat (h : observed m = observed n) :
    n.a.heat m.o.d = m.a.heat m.o.d ↔ m = n := by
  refine ⟨fun he => ?_,by rintro rfl; rfl⟩
  have hn := (align_data h).second
  rcases lt_trichotomy m.a.g.γ n.a.g.γ with hg|hg|hg
  · exact ((m.fit.heat_strict hn hg).ne' he).elim
  · exact same_trial h (m.fit.unique hn hg)
  exact ((hn.heat_strict m.fit hg).ne he).elim

theorem five_exact :
    (∃ Q, fiveRules D X ones ε 0 Q) ↔ ∀ m n, meets D X ε m n → m = n := by
  rw [five_policy]
  refine forall_congr' fun m => forall_congr' fun n => forall_congr' fun h => ?_
  have hp : 0 < |incidentWeight m.o m.u.start ones| := by
    rw [weight_one m.o m.u.early]
    exact abs_pos.mpr (mul_pos (by norm_num) (neg_pos.mpr m.u.early)).ne'
  rw [mul_zero,←mul_zero |incidentWeight m.o m.u.start ones|,mul_le_mul_left hp,abs_nonpos_iff,sub_eq_zero,distinct_heat h.2.2.1]

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.observed_gap
#print axioms Kasumi.Impact.Entropic.five_policy
#print axioms Kasumi.Impact.Entropic.isolated_positive
#print axioms Kasumi.Impact.Entropic.isolated_ratio
#print axioms Kasumi.Impact.Entropic.incident_policy
#print axioms Kasumi.Impact.Entropic.distinct_heat
#print axioms Kasumi.Impact.Entropic.five_exact
