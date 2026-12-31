import ImpactTwinRecovery
import ImpactBands

/-! With an exact arrival time, the entire ambiguity class of an
unmatched paired film consists of the two displayed experiments.
This includes every aligned, fitted candidate on the common box. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Film

abbrev Statistic := (S : Stack) → Window S → ℝ

variable {d : Setup} {o : Shot} {a b c : Fluid} {S T U : Stack}
  {u : Window S} {v : Window T} {w : Window U}

theorem same_statistics (h : S = T) (q : Shared u v) :
    ∀ F : Statistic, F S u = F T v := by
  subst T
  intro F
  rw [shared_window_eq q]

namespace Aligned

theorem diagonal (q : Aligned d o a b u v) : Aligned d o a a u u :=
  ⟨q.first,q.first,q.gas,q.gas,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩,
    q.oriented,q.oriented,q.thermal⟩

theorem third (p : Aligned d o a b u v) (q : Aligned d o a c u w) :
    Aligned d o b c v w :=
  ⟨p.second,q.second,p.other,q.other,p.liquid.symm.trans q.liquid,p.solid.symm.trans q.solid,
    p.depth.symm.trans q.depth,p.signal.symm.trans q.signal,p.rest.symm.trans q.rest,
    ⟨p.shared.start.symm.trans q.shared.start,p.shared.finish.symm.trans q.shared.finish,
      p.shared.left.symm.trans q.shared.left,p.shared.right.symm.trans q.shared.right⟩,
    p.stable,q.stable,p.thermal.trans_eq p.shared.start⟩

theorem contact_iff (q : Aligned d o a b u v) :
    S.arrive = T.arrive ↔ Echo.signal o S.liquid.load a = Echo.signal o S.liquid.load b := by
  rw [←q.downstream_iff,Echo.signal,Echo.signal,←q.gas,←q.other]
  constructor
  · intro h
    rw [h.transmitted_equal,q.liquid]
  intro h
  refine ⟨q.liquid,q.solid,q.depth,incident_eq q.liquid ?_⟩
  exact h.trans (congrArg (fun R : Fluid => T.gas.star R.load) q.liquid)

end Aligned

namespace PairedFilm

variable (q : PairedFilm d o a b u v)
include q

theorem soft_receiver : S.liquid.load.Z o.d < o.Z := by
  have h : (incident o a).star S.liquid.load ≤ o.d := by
    rw [←q.twin.gas]
    exact (show S.water.d < o.d from q.twin.small.trans (by linarith [o.rise])).le
  exact (((incident o a).release S.liquid.load).mp h).trans_eq q.twin.first.Z
    |>.lt_of_ne q.twin.mismatch

theorem candidates_exact (r : Aligned d o a c u w) :
    S.arrive = U.arrive ↔ a = c ∨ b = c := by
  rw [r.contact_iff]
  have he := q.aligned.contact_iff.mp q.observed.arrive
  have hn : a ≠ b := fun h => q.twin.order.ne (congrArg (fun x : Fluid => x.g.γ) h)
  constructor
  · exact fun h => (no_third (signal_valley q.soft_receiver) q.twin.first q.twin.second
      r.second he h).resolve_left hn
  rintro (h|h)
  · rw [h]
  rw [←h,he]

theorem alternatives_complete (r : Aligned d o a c u w) (h : S.arrive = U.arrive) :
    (∀ F : Statistic, F S u = F U w) ∨ (∀ F : Statistic, F T v = F U w) := by
  rcases (q.candidates_exact r).mp h with he|he
  · exact .inl (same_statistics (r.identical he) r.shared)
  have k := q.aligned.third r
  exact .inr (same_statistics (k.identical he) k.shared)

end PairedFilm

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.same_statistics
#print axioms Kasumi.Impact.Echo.Aligned.diagonal
#print axioms Kasumi.Impact.Echo.Aligned.third
#print axioms Kasumi.Impact.Echo.Aligned.contact_iff
#print axioms Kasumi.Impact.Echo.PairedFilm.soft_receiver
#print axioms Kasumi.Impact.Echo.PairedFilm.candidates_exact
#print axioms Kasumi.Impact.Echo.PairedFilm.alternatives_complete
