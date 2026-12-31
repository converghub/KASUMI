import ImpactTwinThreshold

/-! The threshold for exact recovery of the five totals is also
necessary and sufficient for identifying the entire experiment.
The selector operates on a single noisy number after fixing the
exact arrival time and the common experimental controls. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Film

abbrev Experiment := Σ S : Stack, Window S

def identifiesRun (d : Setup) (o : Shot) (a : Fluid) {S : Stack} (u : Window S)
    (X : Statistic) (ε : ℝ) (Q : ℝ → Experiment) :=
  ∀ (c : Fluid) (U : Stack) (w : Window U), Aligned d o a c u w →
    S.arrive = U.arrive → ∀ z, |z-X U w| ≤ ε → Q z = ⟨U,w⟩

def chooseRun {S T : Stack} (u : Window S) (v : Window T)
    (X : Statistic) (ε z : ℝ) : Experiment :=
  if |z-X S u| ≤ ε then ⟨S,u⟩ else ⟨T,v⟩

variable {d : Setup} {o : Shot} {a b c : Fluid} {S T U : Stack}
  {u : Window S} {v : Window T} {w : Window U} {t ε : ℝ}

namespace Aligned

theorem same_experiment (q : Aligned d o a b u v) (h : a = b) :
    (⟨S,u⟩ : Experiment) = ⟨T,v⟩ := by
  have ht := q.identical h
  have k := q.shared
  subst T
  rw [shared_window_eq k]

end Aligned

namespace PairedFilm

variable (q : PairedFilm d o a b u v)
include q

theorem choose_correct (X : Statistic) (h : 2*ε < |X S u-X T v|) :
    identifiesRun d o a u X ε (chooseRun u v X ε) := by
  intro c U w r he z hz
  rcases (q.candidates_exact r).mp he with k|k
  · rw [←same_statistics (r.identical k) r.shared X] at hz
    rw [chooseRun,if_pos hz]
    exact r.same_experiment k
  have p := q.aligned.third r
  rw [←same_statistics (p.identical k) p.shared X] at hz
  have hk : ¬ |z-X S u| ≤ ε := by
    intro hk
    have hd := abs_sub_le (X S u) z (X T v)
    rw [abs_sub_comm (X S u) z] at hd
    linarith only [hd,h,hz,hk]
  rw [chooseRun,if_neg hk]
  exact p.same_experiment k

theorem choose_iff (X : Statistic) :
    (∃ Q, identifiesRun d o a u X ε Q) ↔ 2*ε < |X S u-X T v| := by
  refine ⟨?_,fun h => ⟨_,q.choose_correct X h⟩⟩
  rintro ⟨Q,h⟩
  by_contra hn
  obtain ⟨h₁,h₂⟩ := center_bounds (show |X S u - X T v|/2 ≤ ε by linarith only [hn])
  have e := (h a S u q.aligned.diagonal rfl _ h₁).symm.trans
    (h b T v q.aligned q.observed.arrive _ h₂)
  have hr : record d u = record d v := congrArg (fun x : Experiment => record d x.2) e
  exact q.observed.separated hr

theorem complete_threshold (j i : Bool) (ht : 0 < t) (he : t ≤ u.finish)
    (y z α β γ : ℝ) (hε : 0 ≤ ε) :
    let X := quadraticGauge d j i t y z α β γ
    ((∃ Q, identifiesRun d o a u X ε Q) ↔
      (∃ H, fiveGuarantee d o a u X ones ε 0 H)) ∧
    ((∃ Q, identifiesRun d o a u X ε Q) ↔ 2*ε < |γ| * t^3 * inertiaGap S T) := by
  have h := q.gauge_separation j i ht he y z α β γ
  dsimp only at h ⊢
  rw [q.choose_iff,h,q.exact_threshold j i ht he y z α β γ hε]
  exact ⟨Iff.rfl,Iff.rfl⟩

end PairedFilm

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.Aligned.same_experiment
#print axioms Kasumi.Impact.Echo.PairedFilm.choose_correct
#print axioms Kasumi.Impact.Echo.PairedFilm.choose_iff
#print axioms Kasumi.Impact.Echo.PairedFilm.complete_threshold
