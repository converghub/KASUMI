import ImpactTwinTrace

/-! Measurement and thermal recovery on aligned experiments. A known
unmatched liquid suffices with one strictly convex moment and arrival.
At match the only hidden thermal channel is the original shock. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Film Set

structure Recovered (d : Setup) {S T : Stack} (u : Window S) (v : Window T) : Prop where
  record : Film.record d u = Film.record d v
  mixture : Solution.pair d u = Solution.pair d v
  fields : Solution.field d u = Solution.field d v
  solid : Solution.motion d S = Solution.motion d T
  ledger : Solution.ledger d u = Solution.ledger d v
  heat : Solution.heating d u = Solution.heating d v
  entropy : Solution.production d u = Solution.production d v

variable {d : Setup} {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}
  {t : ℝ} {f : ℝ → ℝ}

namespace Aligned

variable (q : Aligned d o a b u v)
include q

theorem shock_iff (h : S.arrive = T.arrive) :
    (Solution.ledger d u).front = (Solution.ledger d v).front ↔ a = b := by
  have hp : 0 < 4 * (-u.start) := mul_pos (by norm_num) (neg_pos.mpr u.early)
  rw [eq_comm,←sub_eq_zero,(q.downstream_iff.mpr h).totals_gap q.shared
    q.first q.second q.gas q.other d q.oriented,mul_eq_zero,or_iff_right hp.ne',sub_eq_zero,
    eq_comm,q.first.heat_iff q.second]

theorem recovery_iff : Recovered d u v ↔ a = b := by
  constructor
  · intro h
    exact (q.shock_iff (congrArg Capture.arrival h.record)).mp
      (congrArg Balance.Ledger.front h.ledger)
  intro h
  obtain ⟨hm,hf,hs,hl,hq,he⟩ := q.same_solution h
  exact ⟨q.capture_iff.mpr (.inl h),hm,hf,hs,hl,hq,he⟩

theorem recover_convex (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish) (y z : ℝ)
    (hf : StrictConvexOn ℝ (Icc u.left (S.water.v*t)) f)
    (hc : ContinuousOn f (Icc u.left (S.water.v*t)))
    (hn : S.liquid.load.Z o.d ≠ o.Z) :
    let M := reading S.liquid S.depth u.left j i t y z f
    M (record d u) = M (record d v) ↔ Recovered d u v :=
  (q.convex_reading j i ht he y z hf hc).trans
    (q.capture_iff.trans ((or_iff_left hn).trans q.recovery_iff.symm))

theorem recover_quadratic (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish)
    (y z α β : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (hn : S.liquid.load.Z o.d ≠ o.Z) :
    let M := reading S.liquid S.depth u.left j i t y z (fun x => α+β*x+γ*x^2)
    M (record d u) = M (record d v) ↔ Recovered d u v := by
  have h := q.quadratic_reading j i ht he y z α β γ
  simpa only [hn,hγ,or_false,and_false,q.recovery_iff] using h

theorem thermal_exception (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish) (y z : ℝ)
    (hf : StrictConvexOn ℝ (Icc u.left (S.water.v*t)) f)
    (hc : ContinuousOn f (Icc u.left (S.water.v*t))) :
    let M := reading S.liquid S.depth u.left j i t y z f
    M (record d u) = M (record d v) ∧ Solution.heating d u ≠ Solution.heating d v ↔
      a ≠ b ∧ S.liquid.load.Z o.d = o.Z := by
  have h₀ := q.convex_reading j i ht he y z hf hc
  dsimp only at h₀ ⊢
  rw [h₀]
  constructor
  · rintro ⟨h,h'⟩
    have hn : a ≠ b := fun e => h' (q.recovery_iff.mpr e).heat
    exact ⟨hn,(q.capture_iff.mp h).resolve_left hn⟩
  rintro ⟨hn,hm⟩
  have h := q.matched_capture hm
  refine ⟨h,fun e => hn ((q.shock_iff (congrArg Capture.arrival h)).mp ?_)⟩
  have hx := congrFun (congrFun e ones) 0
  rw [Solution.totals d u q.oriented,Solution.totals d v q.stable] at hx
  exact hx

theorem hidden_heat (h : record d u = record d v) :
    (∀ φ i, i ≠ 0 → Solution.heating d u φ i = Solution.heating d v φ i) ∧
    (∀ φ, Solution.heating d v φ 0 - Solution.heating d u φ 0 =
      incidentWeight o u.start φ * (b.heat o.d - a.heat o.d)) ∧
    ((Solution.ledger d u).front = (Solution.ledger d v).front ↔ a = b) := by
  have ht : S.arrive = T.arrive := congrArg Capture.arrival h
  have p := q.downstream_iff.mpr ht
  exact ⟨p.nonshock q.shared d,p.heat_gap q.shared q.first q.second q.gas q.other d,
    q.shock_iff ht⟩

end Aligned

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.Aligned.shock_iff
#print axioms Kasumi.Impact.Echo.Aligned.recovery_iff
#print axioms Kasumi.Impact.Echo.Aligned.recover_convex
#print axioms Kasumi.Impact.Echo.Aligned.recover_quadratic
#print axioms Kasumi.Impact.Echo.Aligned.thermal_exception
#print axioms Kasumi.Impact.Echo.Aligned.hidden_heat
