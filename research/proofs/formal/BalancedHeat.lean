import BalancedVariance

/-! Two-sided heat certificate at a common mean. Only the Nth difference, the mean, and pooled variance enter the band. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

def coefficient (N : ℕ) (b : Range) (V : ℝ) :=
  ((N:ℝ)+2)/2*amplitude b N*(V-span b^2/2)

def heatInterval (a b : Range) (N : ℕ) (V t : ℝ) :=
  Icc (64*t*coefficient N b V*pole (N+2) a.hi)
      (64*t*coefficient N b V*pole (N+2) a.lo)

theorem flip_variance (hn : 2≤N) (hp : Pair N S T) :
    variance S T=variance T S := by
  rw [variance,variance,totalSquare,totalSquare,same_mean hn hp,hp.left,hp.right,add_comm]

theorem abs_response (hn : 2≤N) (hp : Pair N S T) (hb : b.lo<b.hi)
    (hl : a.lo≤b.lo) (hh : b.hi≤a.hi)
    (hd : |lastGap N S T|=amplitude b N) (hm : mean S=midpoint b) :
    0≤coefficient N b (variance S T) ∧
    ∃ z, Admits a z ∧ |inverse S-inverse T|-splitRate b N=
      coefficient N b (variance S T)*pole (N+2) z := by
  have hv (X Y : Train a) (hq : Pair N X Y) (hg : inverse Y≤ inverse X)
      (he : |lastGap N X Y|=amplitude b N) (hμ : mean X=midpoint b) :
       0≤coefficient N b (variance X Y) ∧
       ∃ z, Admits a z ∧ |inverse X-inverse Y|-splitRate b N=
         coefficient N b (variance X Y)*pole (N+2) z := by
    have ht := (oriented hn hq hg).trans he
    have hp' := cosine_mass hb hn
    have hv' := sub_nonneg.mpr (lower_spread hn hq hb ht hμ)
    refine ⟨by unfold coefficient;positivity,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hg),←pole_value hn,←pole_diff]
    exact variance_remainder hn hq hb ht hμ hl hh (pole_smooth a _)
  rcases le_total (inverse T) (inverse S) with hg|hg
  · exact hv S T hp hg hd hm
  rw [flip_variance hn hp,abs_sub_comm]
  exact hv T S (swapped hp) hg ((abs_sub_comm _ _).trans hd) ((same_mean hn hp).symm.trans hm)

open SlipShock (I)
theorem heat (hn : 2≤N) (hp : Pair N S T) (hb : b.lo<b.hi)
    (hl : a.lo≤b.lo) (hh : b.hi≤a.hi)
    (hd : |lastGap N S T|=amplitude b N) (hm : mean S=midpoint b)
    (D₀ : ℝ) (u : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0≤L i)
    (ht : t∈Icc 0 (window a)) :
    |readShock D₀ u y α L hL S t-readShock D₀ u y α L hL T t|-64*t*splitRate b N ∈
      heatInterval a b N (variance S T) t := by
  obtain ⟨hw,z,hz,he⟩ := abs_response hn hp hb hl hh hd hm
  have ht' : 0≤64*t := mul_nonneg (by norm_num) ht.1
  rw [gap_formula _ _ _ _ _ _ _ hn ht hp.matches',abs_mul,abs_of_nonneg ht',
    ←mul_sub,he,←mul_assoc]
  have hg := pole_limits (N+2) z hz
  exact ⟨mul_le_mul_of_nonneg_left hg.1 (mul_nonneg ht' hw),
    mul_le_mul_of_nonneg_left hg.2 (mul_nonneg ht' hw)⟩

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.flip_variance
#print axioms Kasumi.Buried.Moment.Balanced.abs_response
#print axioms Kasumi.Buried.Moment.Balanced.heat
