import MomentIsolation

/-! Compact two-derivative rigidity via the two measured deficits, independent of any continuation of the response beyond the instrument range. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

theorem gap_positive (h : Smooth a (N+2) D)
    (hd : ∀ z, Admits a z → 0<D N z)
    (he : ∀ z, Admits a z → 0<D (N+1) z)
    (hn : 2≤N) (hp : Pair N S T) (hg : inverse T ≤ inverse S)
    (hl : b.lo=a.lo) (hb : b.lo<b.hi) (hh : b.hi≤a.hi)
    (hm : |lastGap N S T|≤amplitude b N) :
    0≤extremum b N D-diff D S T ∧
    (diff D S T=extremum b N D ↔
      |lastGap N S T|=amplitude b N ∧ mean S=midpoint b) := by
  obtain ⟨c,hc,hw,hg'⟩ := calibrate hn hm
  have hv := nonnegative_displacement hn hp hg hl hh hc hw hg'
  obtain ⟨x,y,hx,hy,ht⟩ := decompose hn hp hg hl hh hc hw hg' h hb
  have hu := hd x hx
  have hy' := he y hy
  have h₁ := mul_nonneg (sub_nonneg.mpr hm) hu.le
  have h₂ := mul_nonneg (weight_nonneg (abs_nonneg (lastGap N S T)) hv N) hy'.le
  refine ⟨ht.symm ▸ add_nonneg h₁ h₂,?_⟩
  constructor
  · intro hf
    have hM : |lastGap N S T|=amplitude b N := by
      by_contra ha
      have hs := mul_pos (sub_pos.mpr (lt_of_le_of_ne hm ha)) hu
      linarith only [hf,ht,h₂,hs]
    refine ⟨hM,?_⟩
    have hc' := nonnegative_displacement hn hp hg hl hh rfl le_rfl hM
    by_contra ha
    have hy₀ := sub_pos.mpr (lt_of_le_of_ne hc' (Ne.symm ha))
    obtain ⟨z,hz,hf'⟩ := fixed_moment h hn hp hg hl hb hh hM
    rw [hf,sub_self,hM] at hf'
    have ha' := cosine_mass hb hn
    have hz' := he z hz
    exact (show 0<((N:ℝ)+1)*amplitude b N*(mean S-midpoint b)*D (N+1) z by positivity).ne hf'
  rintro ⟨hM,hc'⟩
  obtain ⟨z,_,hf'⟩ := fixed_moment h hn hp hg hl hb hh hM
  rw [hc',sub_self,mul_zero,zero_mul] at hf'
  exact (sub_eq_zero.mp hf').symm

theorem sharp_iff (h : Smooth a (N+2) D)
    (hd : ∀ z, Admits a z → 0<D N z)
    (he : ∀ z, Admits a z → 0<D (N+1) z)
    (hn : 2≤N) (hp : Pair N S T) (hg : inverse T ≤ inverse S)
    (hl : b.lo=a.lo) (hb : b.lo<b.hi) (hh : b.hi≤a.hi)
    (hm : |lastGap N S T|≤amplitude b N) :
    diff D S T=extremum b N D ↔ S.points.Perm (ringTrain b N 0).points ∧
      T.points.Perm (ringTrain b N Real.pi).points := by
  constructor
  · intro hv
    obtain ⟨hM,hc⟩ := (gap_positive h hd he hn hp hg hl hb hh hm).2.mp hv
    exact (isolated hn hp hg hl hb hh hM).mp hc
  rintro ⟨h₁,h₂⟩
  exact congrArg₂ (fun x y : ℝ => x-y) ((h₁.map (D 0)).sum_eq) ((h₂.map (D 0)).sum_eq)

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.gap_positive
#print axioms Kasumi.Buried.Moment.sharp_iff
