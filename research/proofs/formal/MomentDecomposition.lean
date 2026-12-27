import MomentRange

/-! A two-term mean value identity for every response with continuous normalized derivatives through order N+1, without sign conditions. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range}

theorem distinct_or_zero (hn : 2≤N) (hp : Pair N S T)
    (hg : inverse T ≤ inverse S) (hm : |lastGap N S T|=amplitude b N) :
    (inverse T < inverse S ∧ b.lo<b.hi) ∨ (inverse T=inverse S ∧ b.lo=b.hi) := by
  have he := (oriented hn hp hg).trans hm
  rcases b.valid.eq_or_lt with hb|hb
  · have hv := (collapsed hb pole (by omega : 0<N)).2
    refine .inr ⟨le_antisymm hg (le_of_not_gt (fun ht => ?_)),hb⟩
    have hu : 0<orientation S T N := (signed_equiv hn hp).1.mpr ht
    exact hu.ne (he.trans hv).symm
  refine .inl ⟨(signed_equiv hn hp).1.mp ?_,hb⟩
  exact (cosine_mass hb hn).trans_eq he.symm

variable (hn : 2≤N) (hp : Pair N S T) (hg : inverse T ≤ inverse S)
    (hl : b.lo=a.lo) (hh : b.hi≤a.hi)
    (hc : c.lo=b.lo) (hw : c.hi≤b.hi) (hm : |lastGap N S T|=amplitude c N)
include hn hp hg hl hh hc hw hm

theorem nonnegative_displacement : midpoint c ≤ mean S := by
  rcases distinct_or_zero hn hp hg hm with ⟨hv,ht⟩|⟨_,ht⟩
  · exact mean_ge hn hp hv (hc.trans hl) ht (hw.trans hh) hm
  rw [midpoint,←ht,hc,hl,show (a.lo+a.lo)/2=a.lo by ring]
  exact mean_lower hp (by omega)

theorem shape_part (h : Smooth a (N+2) D) :
    ∃ z, Admits a z ∧ extremum c N D-diff D S T=
      ((N:ℝ)+1)*|lastGap N S T| *(mean S-midpoint c)*D (N+1) z := by
  rcases distinct_or_zero hn hp hg hm with ⟨_,ht⟩|⟨hv,ht⟩
  · exact fixed_moment h hn hp hg (hc.trans hl) ht (hw.trans hh) hm
  obtain ⟨he,h₀⟩ := collapsed ht D (by omega : 0<N)
  refine ⟨a.lo,⟨le_rfl,a.valid⟩,?_⟩
  rw [diff_of_zero hn hp hv.symm,he,hm,h₀];ring

theorem decompose (h : Smooth a (N+2) D) (hb : b.lo<b.hi) :
    ∃ x y, Admits a x ∧ Admits a y ∧
    extremum b N D-diff D S T=
      (amplitude b N-|lastGap N S T|)*D N x+
      ((N:ℝ)+1)*|lastGap N S T| *(mean S-midpoint c)*D (N+1) y := by
  have h' : Smooth a (N+1) D :=
    ⟨fun i hi => h.cont i (by omega),fun i hi => h.der i (by omega)⟩
  obtain ⟨x,hx,h₁⟩ := two_widths h' hn hb hl hh hc hw
  obtain ⟨y,hy,h₂⟩ := shape_part hn hp hg hl hh hc hw hm h
  refine ⟨x,y,hx,hy,?_⟩
  rw [←h₂,hm,←h₁]
  ring

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.distinct_or_zero
#print axioms Kasumi.Buried.Moment.nonnegative_displacement
#print axioms Kasumi.Buried.Moment.shape_part
#print axioms Kasumi.Buried.Moment.decompose
