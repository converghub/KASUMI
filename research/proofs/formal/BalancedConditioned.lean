import BalancedRisk

/-! Exact minimax shock errors conditional on a known mean, or on a mean and variance, whenever the last sensor permits the corresponding extremal pair. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

theorem variances (hn : 3≤N) (hp : Pair N S T) :
    variance S S=variance S T ∧ variance T T=variance S T := by
  have he := same_mean (by omega) hp
  simp only [variance,totalSquare,hp.matches' 2 (by omega),hp.left,hp.right,he,and_self]

theorem mean_cap (hn : 2≤N) (hp : Pair N S T) (hl : b.lo=a.lo) (hu : mean T≤midpoint b) :
    |lastGap N S T|≤amplitude b N := by
  rcases (abs_nonneg (lastGap N S T)).eq_or_lt with h|h
  · exact h.ge.trans (amp_pos ..)
  obtain ⟨c,hc,ht,_,he,hm⟩ := center_exists hn hp h
  rw [←same_mean hn hp,hm] at hu
  have hs : span c≤span b := by
    unfold midpoint at hu;unfold span;linarith only [hu,hl,ht]
  exact he.trans_le (amplitude_mono hs N)

def fixedStats (b : Range) (S : Train a) :=
  mean S=midpoint b ∧ variance S S=span b^2/2

def cappedStats (b : Range) (S : Train a) :=
  mean S=midpoint b ∧ variance S S≤span b^2/2

theorem calibrated (a : Range) (hn : 3≤N) (hl : a.lo≤b.lo) (hh : b.hi≤a.hi) (φ : ℝ)
    (hφ : φ∈({0,Real.pi} : Set ℝ)) :
    fixedStats b (rebase (ringTrain b N φ) a hl hh) := by
  refine ⟨cosine_mean b (by omega) φ,?_⟩
  have hc := pooled_variance b (by omega : 2≤N)
  have h := variances hn (pair_ring b (by omega : 2≤N))
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hφ
  rcases hφ with rfl|rfl
  · exact h.1.trans hc
  exact h.2.trans hc

open SlipShock (I)
variable (D₀ : ℝ) (u : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0≤L i)
    (t : ℝ) {s ε K : ℝ} {P : Train a → Prop}

variable (ht : t∈Icc 0 (window a)) (h₀ : 0≤s) (hc : saturation a s b N≤ε)
include ht h₀ hc

theorem mean_risk (hn : 2≤N) (hl : b.lo=a.lo) (hh : b.hi≤a.hi) :
    bestFor D₀ u y α L hL t a b s ε N (fun S => mean S=midpoint b) K := by
  apply sharp_risk D₀ u y α L hL t hn ht h₀ hl.ge hh hc
    (fun φ _ => cosine_mean b hn φ)
  intro S T hp hm
  exact bounded_width hl hn hp.left hp.right hp.matches' (mean_cap hn hp hl hm.le)

theorem variance_risk (hn : 3≤N) (hl : a.lo≤b.lo) (hh : b.hi≤a.hi)
    (hb : b.lo<b.hi) (hr : resolved a b N) :
    bestFor D₀ u y α L hL t a b s ε N (fixedStats b) K ∧
    bestFor D₀ u y α L hL t a b s ε N (cappedStats b) K := by
  have he : ∀ {X : Train a}, fixedStats b X → cappedStats b X :=
    fun h => ⟨h.1,h.2.le⟩
  have hu {S T : Train a} (hp : Pair N S T) (h : cappedStats b T) :
      |inverse S-inverse T|≤splitRate b N :=
    fixed_variance (by omega) hp hb hr ((same_mean (by omega) hp).trans h.1)
      ((variances hn hp).2.symm.trans_le h.2)
  exact ⟨sharp_risk D₀ u y α L hL t (by omega) ht h₀ hl hh hc
      (calibrated a hn hl hh) (fun hp h => hu hp (he h)),
    sharp_risk D₀ u y α L hL t (by omega) ht h₀ hl hh hc
      (fun φ hφ => he (calibrated a hn hl hh φ hφ)) hu⟩

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.variances
#print axioms Kasumi.Buried.Moment.Balanced.mean_cap
#print axioms Kasumi.Buried.Moment.Balanced.calibrated
#print axioms Kasumi.Buried.Moment.Balanced.mean_risk
#print axioms Kasumi.Buried.Moment.Balanced.variance_risk
