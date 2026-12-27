import MomentDecomposition

/-! Two-sided bounds controlled by two moments only. -/
noncomputable section
namespace Kasumi.Buried.Moment
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

def deficit (N : ℕ) (b c : Range) (m G u v : ℝ) :=
  (amplitude b N-G)*u+((N:ℝ)+1)*G*(m-midpoint c)*v

variable {c : Range} {u v u' v' : ℝ}

theorem weight_nonneg {G m : ℝ} (hG : 0≤G) (hm : midpoint c≤m) (N : ℕ) :
    0≤((N:ℝ)+1)*G*(m-midpoint c) :=
  mul_nonneg (mul_nonneg (by positivity) hG) (sub_nonneg.mpr hm)

theorem deficit_mono {G m : ℝ} (hG : 0≤G) (hw : G≤amplitude b N)
    (hm : midpoint c≤m) (hu : u≤u') (hv : v≤v') :
    deficit N b c m G u v≤deficit N b c m G u' v' :=
  add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hw))
    (mul_le_mul_of_nonneg_left hv (weight_nonneg hG hm N))

theorem stability (hn : 2≤N) (hp : Pair N S T) (hg : inverse T ≤ inverse S)
    (hl : b.lo=a.lo) (hb : b.lo<b.hi) (hh : b.hi≤a.hi)
    (hc : c.lo=b.lo) (hw : c.hi≤b.hi) (hm : |lastGap N S T|=amplitude c N)
    (hM : |lastGap N S T|≤amplitude b N)
    (h : Smooth a (N+2) D)
    (hu : ∀ z, Admits a z → D N z ∈ Icc u u')
    (hv : ∀ z, Admits a z → D (N+1) z ∈ Icc v v') :
    extremum b N D-diff D S T ∈
      Icc (deficit N b c (mean S) |lastGap N S T| u v)
          (deficit N b c (mean S) |lastGap N S T| u' v') := by
  have he := nonnegative_displacement hn hp hg hl hh hc hw hm
  obtain ⟨x,y,hx,hy,ht⟩ := decompose hn hp hg hl hh hc hw hm h hb
  rw [ht]
  exact ⟨deficit_mono (abs_nonneg _) hM he (hu x hx).1 (hv y hy).1,
    deficit_mono (abs_nonneg _) hM he (hu x hx).2 (hv y hy).2⟩

theorem same_mean (hn : 2≤N) (hp : Pair N S T) : mean S=mean T := by
  rw [mean,mean,hp.left,hp.right,hp.matches' 1 (by omega)]

end Kasumi.Buried.Moment
#print axioms Kasumi.Buried.Moment.weight_nonneg
#print axioms Kasumi.Buried.Moment.deficit_mono
#print axioms Kasumi.Buried.Moment.stability
#print axioms Kasumi.Buried.Moment.same_mean
