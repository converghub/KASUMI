import BalancedRadius

/-! With two or three pressures the variance comparison needs no contrast condition. At three, the actual common variance is observed. -/
noncomputable section
namespace Kasumi.Buried.Moment.Balanced
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {F G f g : ℝ → ℝ} {q m d t : ℝ} {r : Coords N}

theorem average_variance (hn : 2≤N) (hp : Pair N S T) :
    variance S S+variance T T=2*variance S T := by
  rw [variance,variance,variance,totalSquare,totalSquare,totalSquare,
    same_mean hn hp,hp.left,hp.right]
  have hn' : (N:ℝ)≠0 := by positivity
  field_simp
  ring

theorem cell_cap (hn : 2≤N) (hk : N≤3) (hp : Pair N S T)
    (ha : variance S T≤span b^2/2) :
    ((N:ℝ)-1)*variance S S ≤ span b^2 := by
  rcases hn.eq_or_lt with rfl|h
  · have he := average_variance le_rfl hp
    have h₀ := nonnegative hp.right (by omega)
    norm_num
    linarith only [ha,he,h₀]
  have hv := (variances h hp).1
  rw [show (N:ℝ)=3 by exact_mod_cast (by omega : N=3),hv]
  linarith only [ha]

theorem unconditional (hn : 2≤N) (hk : N≤3) (hp : Pair N S T) (hb : b.lo<b.hi)
    (hm : mean S=midpoint b) (ha : variance S T≤span b^2/2) :
    |inverse S-inverse T|≤splitRate b N := by
  have h₁ := cell_cap hn hk hp ha
  have h₂ := cell_cap hn hk (swapped hp) ((flip_variance hn hp).symm.trans_le ha)
  let A : Train b := ⟨S.points,fun p hp' => localize hn hp.left p hp' hm h₁⟩
  let B : Train b := ⟨T.points,fun p hp' =>
    localize hn hp.right p hp' ((same_mean hn hp).symm.trans hm) h₂⟩
  exact largest_abs (A:=A) (B:=B) hb hn hp.left hp.right hp.matches'

open SlipShock (I)
variable (D₀ : ℝ) (u : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0≤L i)
    (t : ℝ) {s ε K : ℝ} {P : Train a → Prop}

theorem triple_risk (ht : t∈Icc 0 (window a)) (h₀ : 0≤s)
    (hc : saturation a s b 3≤ε) (hl : a.lo≤b.lo) (hh : b.hi≤a.hi) (hb : b.lo<b.hi) :
    bestFor D₀ u y α L hL t a b s ε 3 (fixedStats b) K ∧
    bestFor D₀ u y α L hL t a b s ε 3 (cappedStats b) K := by
  have he : ∀ {X : Train a}, fixedStats b X → cappedStats b X :=
    fun h => ⟨h.1,h.2.le⟩
  have hu {S T : Train a} (hp : Pair 3 S T) (h : cappedStats b T) :
      |inverse S-inverse T|≤splitRate b 3 :=
    unconditional (by omega) le_rfl hp hb ((same_mean (by omega) hp).trans h.1)
      ((variances le_rfl hp).2.symm.trans_le h.2)
  exact ⟨sharp_risk D₀ u y α L hL t (by omega) ht h₀ hl hh hc
      (calibrated a le_rfl hl hh) (fun hp h => hu hp (he h)),
    sharp_risk D₀ u y α L hL t (by omega) ht h₀ hl hh hc
      (fun φ hφ => he (calibrated a le_rfl hl hh φ hφ)) hu⟩

end Kasumi.Buried.Moment.Balanced
#print axioms Kasumi.Buried.Moment.Balanced.average_variance
#print axioms Kasumi.Buried.Moment.Balanced.cell_cap
#print axioms Kasumi.Buried.Moment.Balanced.unconditional
#print axioms Kasumi.Buried.Moment.Balanced.triple_risk
