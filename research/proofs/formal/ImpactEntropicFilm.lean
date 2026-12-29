import ImpactEntropicBands
import ImpactTwinSelection

/-! Couple the incident law to all six entropy entries of an aligned
film. A single positive-weight test on the front carries exactly the
same equality information as the complete production functional.
At the critical width neither reveals the different shock heats. -/
noncomputable section
namespace Kasumi.Impact.Entropic
open Coupled Film Echo

variable {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}
  {d : Setup} {φ : Bool → Scalar}

theorem front_test (q : Aligned d o a b u v) (he : S.arrive = T.arrive)
    (hφ : incidentWeight o u.start φ ≠ 0) :
    Solution.production d u φ 0 = Solution.production d v φ 0 ↔
      a.production o.d = b.production o.d := by
  have p := q.downstream_iff.mpr he
  rw [eq_comm,←sub_eq_zero,p.entropy_gap q.shared q.first q.second q.gas q.other,
    mul_eq_zero,or_iff_right hφ,sub_eq_zero,eq_comm]

theorem full_test (q : Aligned d o a b u v) (he : S.arrive = T.arrive) :
    Solution.production d u = Solution.production d v ↔ a.production o.d = b.production o.d := by
  have p := q.downstream_iff.mpr he
  refine ⟨fun h => (front_test q he (positive_weight q.first q.gas u).ne').mp
    (congrFun (congrFun h _) 0),?_⟩
  intro h
  funext ψ i
  by_cases hi : i = 0
  · subst i
    rw [eq_comm,←sub_eq_zero,p.entropy_gap q.shared q.first q.second q.gas q.other,
      h,sub_self,mul_zero]
  exact p.entropy_nonshock q.shared d ψ i hi

theorem probe_equivalent (q : Aligned d o a b u v) (he : S.arrive = T.arrive) :
    Solution.production d u (probe u) 0 = Solution.production d v (probe v) 0 ↔
      Solution.production d u = Solution.production d v := by
  rw [←q.shared.probe_eq,full_test q he]
  exact front_test q he (positive_weight q.first q.gas u).ne'

theorem signed_order (q : Aligned d o a b u v) (he : S.arrive = T.arrive)
    (hg : a.g.γ < b.g.γ) (hφ : 0 < incidentWeight o u.start φ) :
    let c := critical a.g.exponent hg
    Solution.heating d u φ 0 < Solution.heating d v φ 0 ∧
    (Solution.production d u φ 0 < Solution.production d v φ 0 ↔ halfWidth o < c) ∧
    (Solution.production d u = Solution.production d v ↔ halfWidth o = c) ∧
    (Solution.production d v φ 0 < Solution.production d u φ 0 ↔ c < halfWidth o) := by
  have p := q.downstream_iff.mpr he
  have h := p.entropy_gap q.shared q.first q.second q.gas q.other d φ
  have h' := p.heat_gap q.shared q.first q.second q.gas q.other d φ
  obtain ⟨hu,hv,hw⟩ := production_order q.first q.second hg
  dsimp only at hu hv hw ⊢
  refine ⟨?_,?_,(full_test q he).trans hv,?_⟩
  · rw [←sub_pos,h']
    exact mul_pos hφ (sub_pos.mpr (q.first.heat_strict q.second hg))
  · rw [←sub_pos,h,mul_pos_iff_of_pos_left hφ,sub_pos]
    exact hu
  rw [←sub_neg,h,←neg_pos,←mul_neg,mul_pos_iff_of_pos_left hφ,neg_sub,sub_pos]
  exact hw

theorem critical_loss (q : Aligned d o a b u v) (he : S.arrive = T.arrive)
    (hg : a.g.γ < b.g.γ) (hx : halfWidth o = critical a.g.exponent hg) :
    Solution.production d u = Solution.production d v ∧
    (∀ ψ i, i ≠ 0 → Solution.heating d u ψ i = Solution.heating d v ψ i) ∧
    Solution.heating d u (probe u) 0 < Solution.heating d v (probe v) 0 ∧
    (Solution.ledger d u).front < (Solution.ledger d v).front := by
  have p := q.downstream_iff.mpr he
  exact ⟨(full_test q he).mpr ((production_order q.first q.second hg).2.1.mpr hx),
    p.nonshock q.shared d,p.probe_gap q.shared q.first q.second q.gas q.other hg d,
    p.strict q.shared q.first q.second q.gas q.other d q.oriented hg⟩

theorem weak_recovery (q : Aligned d o a b u v) (he : S.arrive = T.arrive)
    (hw : (1+2*o.G)*halfWidth o ≤ 1) (hφ : incidentWeight o u.start φ ≠ 0) :
    Solution.production d u φ 0 = Solution.production d v φ 0 ↔ Recovered d u v := by
  rw [front_test q he hφ,q.recovery_iff]
  exact (weak_identifies q.first q.second hw).2

theorem critical_exception (q : Aligned d o a b u v) (hg : a.g.γ < b.g.γ) :
    record d u = record d v ∧ Solution.production d u = Solution.production d v ∧
      Solution.heating d u ≠ Solution.heating d v ↔
    S.liquid.load.Z o.d = o.Z ∧ halfWidth o = critical a.g.exponent hg := by
  have hn : a ≠ b := fun e => hg.ne (congrArg (fun f : Fluid => f.g.γ) e)
  constructor
  · rintro ⟨hr,hp,_⟩
    have he : S.arrive = T.arrive := congrArg Capture.arrival hr
    exact ⟨(q.capture_iff.mp hr).resolve_left hn,
      (production_order q.first q.second hg).2.1.mp ((full_test q he).mp hp)⟩
  rintro ⟨hm,hx⟩
  have hr := q.matched_capture hm
  obtain ⟨h,_,ht,_⟩ := critical_loss q (congrArg Capture.arrival hr) hg hx
  refine ⟨hr,h,fun e => ht.ne ?_⟩
  rw [q.shared.probe_eq,e]

end Kasumi.Impact.Entropic
#print axioms Kasumi.Impact.Entropic.front_test
#print axioms Kasumi.Impact.Entropic.full_test
#print axioms Kasumi.Impact.Entropic.probe_equivalent
#print axioms Kasumi.Impact.Entropic.signed_order
#print axioms Kasumi.Impact.Entropic.critical_loss
#print axioms Kasumi.Impact.Entropic.weak_recovery
#print axioms Kasumi.Impact.Entropic.critical_exception
