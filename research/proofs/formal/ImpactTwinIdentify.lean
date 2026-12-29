import ImpactTwinAligned

/-! Sufficiency of arrival time and one weighted density integral.
For an unmatched receiver they determine the fitted gas, hence the
coupled fields and heating functionals. An affine weight contributes
no information beyond the recorded arrival time. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Film Set

variable {d : Setup} {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}
  {t : ℝ} {f : ℝ → ℝ}

namespace PairedFilm

theorem gauge_exact (q : PairedFilm d o a b u v) (j i : Bool) (ht : 0 < t)
    (he : t ≤ u.finish) (y z α β γ : ℝ) :
    let G := gauge S.liquid S.depth u.left j i t y z (fun x => α+β*x+γ*x^2)
    G (record d u) = G (record d v) ↔ γ = 0 := by
  dsimp only
  rw [←sub_eq_zero,q.gauge_quadratic j i ht he y z α β γ,mul_assoc,mul_eq_zero,
    or_iff_left (mul_pos (pow_pos ht 3) q.twin.inertia_positive).ne']

end PairedFilm

namespace Aligned

variable (q : Aligned d o a b u v)
include q

theorem alternatives (h : S.arrive = T.arrive) :
    a = b ∨ S.liquid.load.Z o.d = o.Z ∨ PairedFilm d o a b u v ∨ PairedFilm d o b a v u := by
  by_cases hm : S.liquid.load.Z o.d = o.Z
  · exact .inr (.inl hm)
  rcases lt_trichotomy a.g.γ b.g.γ with hg|hg|hg
  · exact .inr (.inr (.inl (q.paired h hm hg)))
  · exact .inl (q.first.unique q.second hg)
  rw [q.liquid] at hm
  exact .inr (.inr (.inr (q.reverse.paired h.symm hm hg)))

theorem capture_iff :
    record d u = record d v ↔ a = b ∨ S.liquid.load.Z o.d = o.Z := by
  constructor
  · intro h
    rcases q.alternatives (congrArg Capture.arrival h) with h'|h'|p|p
    · exact .inl h'
    · exact .inr h'
    · exact (p.observed.separated h).elim
    exact (p.observed.separated h.symm).elim
  exact fun h => h.elim (fun e => record_eq d (q.identical e) q.shared) q.matched_capture

theorem same_solution (h : a = b) :
    Solution.pair d u = Solution.pair d v ∧ Solution.field d u = Solution.field d v ∧
    Solution.motion d S = Solution.motion d T ∧ Solution.ledger d u = Solution.ledger d v ∧
    Solution.heating d u = Solution.heating d v ∧ Solution.production d u = Solution.production d v := by
  have ht := q.identical h
  have w := q.shared
  subst T
  rw [shared_window_eq w]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem convex_reading (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish) (y z : ℝ)
    (hf : StrictConvexOn ℝ (Icc u.left (S.water.v*t)) f)
    (hc : ContinuousOn f (Icc u.left (S.water.v*t))) :
    let M := reading S.liquid S.depth u.left j i t y z f
    M (record d u) = M (record d v) ↔ record d u = record d v := by
  refine ⟨?_,fun h => by rw [h]⟩
  intro e
  have ha : S.arrive = T.arrive := congrArg Prod.fst e
  have hg : gauge S.liquid S.depth u.left j i t y z f (record d u) =
      gauge S.liquid S.depth u.left j i t y z f (record d v) := congrArg Prod.snd e
  rcases q.alternatives ha with h|h|p|p
  · exact q.capture_iff.mpr (.inl h)
  · exact q.matched_capture h
  · exact ((p.gauge_strict j i ht he y z hf hc).ne' hg).elim
  rw [q.liquid,q.depth,q.shared.left] at hg
  rw [q.shared.left,(q.downstream_iff.mpr ha).water] at hf hc
  exact ((p.gauge_strict j i ht (he.trans_eq q.shared.finish) y z hf hc).ne hg).elim

theorem quadratic_reading (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish) (y z α β γ : ℝ) :
    let M := reading S.liquid S.depth u.left j i t y z (fun x => α+β*x+γ*x^2)
    M (record d u) = M (record d v) ↔
      (a = b ∨ S.liquid.load.Z o.d = o.Z) ∨ S.arrive = T.arrive ∧ γ = 0 := by
  dsimp only [reading]
  rw [Prod.mk.injEq]
  by_cases hm : a = b ∨ S.liquid.load.Z o.d = o.Z
  · rw [q.capture_iff.mpr hm]
    exact iff_of_true ⟨rfl,rfl⟩ (.inl hm)
  rw [or_iff_right hm]
  apply and_congr_right
  intro h
  rcases q.alternatives h with h'|h'|p|p
  · exact (hm (.inl h')).elim
  · exact (hm (.inr h')).elim
  · exact p.gauge_exact j i ht he y z α β γ
  rw [q.liquid,q.depth,q.shared.left,eq_comm]
  exact p.gauge_exact j i ht (he.trans_eq q.shared.finish) y z α β γ

end Aligned

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.PairedFilm.gauge_exact
#print axioms Kasumi.Impact.Echo.Aligned.alternatives
#print axioms Kasumi.Impact.Echo.Aligned.capture_iff
#print axioms Kasumi.Impact.Echo.Aligned.same_solution
#print axioms Kasumi.Impact.Echo.Aligned.convex_reading
#print axioms Kasumi.Impact.Echo.Aligned.quadratic_reading
