import CaseForceWeak
import CaseForcePatch

/-! On each free exterior edge the P2 body test is zero everywhere. -/
namespace Kasumi.CaseForce.Patch.Snapshot

theorem free_trace_nodes : ∀ e : Fin 45, minus e = none →
    ∀ i j : Fin 3, i ≠ (plus e).2 → j ≠ (plus e).2 →
      (node (tri (plus e).1) i j).body = 0 := by
  decide +kernel

theorem free_trace (e : Fin 45) (outlet : minus e = none) (x y : ℝ)
    (edge : coord x y (plus e).2 = 0) :
    p2 Node.body (tri (plus e).1) (coord x y) = 0 := by
  suffices h : pol Node.body (tri (plus e).1) (coord x y) (coord x y) = 0 by rw [p2,h,zero_div]
  unfold pol
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hi : i = (plus e).2
  · simp [hi,edge]
  by_cases hj : j = (plus e).2
  · simp [hj,edge]
  have z := free_trace_nodes e outlet
  simp [net,z i j hi hj,z i i hi hi,z j j hj hj]

end Kasumi.CaseForce.Patch.Snapshot
#print axioms Kasumi.CaseForce.Patch.Snapshot.free_trace_nodes
#print axioms Kasumi.CaseForce.Patch.Snapshot.free_trace
