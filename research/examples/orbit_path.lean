import orbit_step

/-! Enclose the unique real trajectory at every prefix of an arbitrary
finite record. A common exact midpoint drives the mechanical update,
the five heating channels and the thermal feedback at the next step. -/
noncomputable section
namespace Kasumi.Reaction.Orbit
open Finset

variable {I R C : Type} [Fintype I] [Fintype R] [Fintype C]
  (a : Coupling I R C) {h : ℝ} {s : State I C} {p : ℕ → State I C}
  {b : ℕ → Record I C} {N : ℕ}

def trueMid (hh : 0 < h) (s : State I C) :=
  (a.hot s.temp).midpoint hh s.x s.v

theorem initial {r : Record I C} (he : 0 ≤ r.error) (hx : 0 ≤ r.position)
    (hl : r.lo ≤ r.trial.temp) (hu : r.trial.temp ≤ r.hi) :
    Bounds a r r.trial := by
  exact ⟨by simpa [distance] using he,fun i => by simpa using hx,hl,hu⟩

theorem endpoint_bounds (hh : 0 < h) (hk : Supported a) (hp : a.Path h s p)
    (hi : Bounds a (b 0) s) (hs : ∀ n < N, Step a h (b n) (b (n+1))) :
    Bounds a (b N) (p N) := by
  induction N with
  | zero => rwa [hp.1]
  | succ n ih =>
    have hn := Nat.lt_succ_self n
    have he := advance a hh hk (ih fun i h => hs i (h.trans hn)) (hs n hn)
      ((a.hot (p n).temp).midpoint_eq hh (p n).x (p n).v)
    rw [(a.advance_iff hh _ _).mp (hp.2 n)]
    exact he.1

def Cumulative (hh : 0 < h) (b : ℕ → Record I C) (p : ℕ → State I C)
    (k : Option Channel) (m : ℕ) : Prop :=
  (∑ n ∈ range m, h * a.channelRate k (p n).temp (trueMid a hh (p n))) ∈ Set.Icc
    (∑ n ∈ range m, h * ∑ j, a.channelLower k (b n).lo (a.g.applyB (b n).mid)
      (width a (b n)) j)
    (∑ n ∈ range m, h * ∑ j, a.channelUpper k (b n).hi (a.g.applyB (b n).mid)
      (width a (b n)) j)

structure Certified (hh : 0 < h) (b : ℕ → Record I C) (p : ℕ → State I C) (N : ℕ) : Prop where
  state : ∀ n ≤ N, Bounds a (b n) (p n)
  endpoint : ∀ n ≤ N, ∀ i,
    |(p n).v i - (b n).trial.v i| ≤ (b n).error / Real.sqrt a.g.lower
  midpoint : ∀ n < N, ∀ i, |trueMid a hh (p n) i - (b n).mid i| ≤ (b n).speed
  cell : ∀ n ≤ N, ∀ c,
    |(p n).temp c - (b n).trial.temp c| ≤
      max ((b n).hi c - (b n).trial.temp c) ((b n).trial.temp c - (b n).lo c)
  heating : ∀ m ≤ N, ∀ k, Cumulative a hh b p k m

theorem certify (hh : 0 < h) (hk : Supported a) (hp : a.Path h s p)
    (hi : Bounds a (b 0) s) (hs : ∀ n < N, Step a h (b n) (b (n+1))) :
    Certified a hh b p N := by
  have hb (n : ℕ) (hn : n ≤ N) : Bounds a (b n) (p n) :=
    endpoint_bounds a hh hk hp hi (fun i h => hs i (h.trans_le hn))
  have hm (n : ℕ) (hn : n < N) (i : I) :
      |trueMid a hh (p n) i - (b n).mid i| ≤ (b n).speed :=
    (advance a hh hk (hb n hn.le) (hs n hn)
      ((a.hot (p n).temp).midpoint_eq hh (p n).x (p n).v)).2 i
  refine ⟨hb,?_,hm,?_,?_⟩
  · intro n hn i
    exact (velocity a.g (p n) (b n).trial i).trans
      (div_le_div_of_nonneg_right (hb n hn).mechanical (Real.sqrt_nonneg _))
  · intro n hn c
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_sub_right ((hb n hn).hot c) _).trans (le_max_left _ _),
       (sub_le_sub_left ((hb n hn).cold c) _).trans (le_max_right _ _)⟩
  · intro m hmn k
    exact a.cumulative_interval (θ := fun n => (p n).temp) (lo := fun n => (b n).lo)
      (hi := fun n => (b n).hi) (w := fun n => trueMid a hh (p n))
      (z := fun n => a.g.applyB (b n).mid) (δ := fun n => width a (b n))
      hh.le k m (fun n hn => (hb n (hn.le.trans hmn)).cold)
      (fun n hn => (hb n (hn.le.trans hmn)).hot)
      (fun n hn => a.g.row_error (hm n (hn.trans_le hmn)))

/-- Existence and uniqueness are for the original nonlinear recurrence,
independent of any accuracy assumptions on the nonlinear solver. -/
theorem certified_trajectory (hh : 0 < h) (hk : Supported a)
    (hi : Bounds a (b 0) s) (hs : ∀ n < N, Step a h (b n) (b (n+1))) :
    ∃! p, a.Path h s p ∧ Certified a hh b p N := by
  obtain ⟨p,hp,hu⟩ := a.trajectory hh s
  exact ⟨p,⟨hp,certify a hh hk hp hi hs⟩,fun _ h => hu _ h.1⟩

end Kasumi.Reaction.Orbit
end
#print axioms Kasumi.Reaction.Orbit.initial
#print axioms Kasumi.Reaction.Orbit.endpoint_bounds
#print axioms Kasumi.Reaction.Orbit.certify
#print axioms Kasumi.Reaction.Orbit.certified_trajectory
