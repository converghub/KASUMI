import ImpactTwinCandidates

/-! Sharp deterministic recovery under bounded scalar error and
an exact arrival time. Every aligned candidate on the arrival fibre
is covered. The midpoint is required when noise balls touch. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Film

def tracking (Q : ℝ → ℝ) (x A ε E : ℝ) := ∀ z : ℝ, |z-x| ≤ ε → |Q z-A| ≤ E

def nearestOrMid (x y A B ε z : ℝ) :=
  if 2*ε < |x-y| then if |z-x| ≤ ε then A else B else (A+B)/2

def sharpRadius (x y A B ε : ℝ) := if 2*ε < |x-y| then 0 else |A-B|/2

variable {x y A B ε E : ℝ}

theorem center_bounds (h : |x-y|/2 ≤ ε) : |(x+y)/2-x| ≤ ε ∧ |(x+y)/2-y| ≤ ε := by
  rw [show (x+y)/2-x = -(x-y)/2 by ring,show (x+y)/2-y = (x-y)/2 by ring,
    abs_div,abs_div,abs_neg,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  exact ⟨h,h⟩

theorem necessary_radius {Q : ℝ → ℝ} (hε : 0 ≤ ε) (h₁ : tracking Q x A ε E)
    (h₂ : tracking Q y B ε E) : sharpRadius x y A B ε ≤ E := by
  unfold sharpRadius
  split
  · exact (abs_nonneg _).trans (h₁ x (by simpa only [sub_self,abs_zero] using hε))
  rename_i h
  obtain ⟨hx,hy⟩ := center_bounds (show |x-y|/2 ≤ ε by linarith only [h])
  have hm := abs_sub_le A (Q ((x+y)/2)) B
  rw [abs_sub_comm A (Q ((x+y)/2))] at hm
  linarith only [hm,h₁ _ hx,h₂ _ hy]

theorem sufficient_radius (h : sharpRadius x y A B ε ≤ E) :
    tracking (nearestOrMid x y A B ε) x A ε E ∧ tracking (nearestOrMid x y A B ε) y B ε E := by
  unfold sharpRadius at h
  by_cases hs : 2*ε < |x-y|
  · rw [if_pos hs] at h
    constructor
    · intro z hz
      rw [nearestOrMid,if_pos hs,if_pos hz,sub_self,abs_zero]
      exact h
    intro z hz
    have hx : ¬ |z-x| ≤ ε := by
      intro hx
      have hm := abs_sub_le x z y
      rw [abs_sub_comm x z] at hm
      linarith only [hs,hz,hx,hm]
    rw [nearestOrMid,if_pos hs,if_neg hx,sub_self,abs_zero]
    exact h
  rw [if_neg hs] at h
  have hm := center_bounds h
  constructor
  · intro z _
    rw [nearestOrMid,if_neg hs]
    exact hm.1
  intro z _
  rw [nearestOrMid,if_neg hs]
  exact hm.2

def guaranteed (d : Setup) (o : Shot) (a : Fluid) {S : Stack} (u : Window S)
    (X Y : Statistic) (ε E : ℝ) (Q : ℝ → ℝ) :=
  ∀ (c : Fluid) (U : Stack) (w : Window U), Aligned d o a c u w →
    S.arrive = U.arrive → tracking Q (X U w) (Y U w) ε E

variable {d : Setup} {o : Shot} {a b : Fluid} {S T : Stack} {u : Window S} {v : Window T}

namespace PairedFilm

variable (q : PairedFilm d o a b u v)
include q

theorem two_checks (X Y : Statistic) (Q : ℝ → ℝ) :
    guaranteed d o a u X Y ε E Q ↔
      tracking Q (X S u) (Y S u) ε E ∧ tracking Q (X T v) (Y T v) ε E := by
  constructor
  · exact fun h => ⟨h a S u q.aligned.diagonal rfl,h b T v q.aligned q.observed.arrive⟩
  rintro ⟨hu,hv⟩ c U w r h
  rcases q.alternatives_complete r h with k|k
  · rw [←k X,←k Y]
    exact hu
  rw [←k X,←k Y]
  exact hv

theorem best_estimator (X Y : Statistic) (ε : ℝ) :
    guaranteed d o a u X Y ε (sharpRadius (X S u) (X T v) (Y S u) (Y T v) ε)
      (nearestOrMid (X S u) (X T v) (Y S u) (Y T v) ε) :=
  (q.two_checks X Y _).mpr (sufficient_radius le_rfl)

theorem exact_radius (X Y : Statistic) (hε : 0 ≤ ε) :
    (∃ Q, guaranteed d o a u X Y ε E Q) ↔
      sharpRadius (X S u) (X T v) (Y S u) (Y T v) ε ≤ E := by
  constructor
  · rintro ⟨Q,h⟩
    obtain ⟨h₁,h₂⟩ := (q.two_checks X Y Q).mp h
    exact necessary_radius hε h₁ h₂
  intro h
  exact ⟨_,(q.two_checks X Y _).mpr (sufficient_radius h)⟩

end PairedFilm

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.center_bounds
#print axioms Kasumi.Impact.Echo.necessary_radius
#print axioms Kasumi.Impact.Echo.sufficient_radius
#print axioms Kasumi.Impact.Echo.PairedFilm.two_checks
#print axioms Kasumi.Impact.Echo.PairedFilm.best_estimator
#print axioms Kasumi.Impact.Echo.PairedFilm.exact_radius
