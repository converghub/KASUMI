import MedianHeatOrdering

/-! Every set of sorted triples compatible with one reported median and exact first two sums admits a single common synthetic raw vector. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.MedianHeat
open Set Optic Median
variable {c e t u v w x y z a b h k s q d r B : ℝ} {m i j : ℕ}
variable {δ ε ξ ρ : ℚ} {U V : List ℝ}
structure Trace (a e d v x t z : ℝ) : Prop where
  lo : 0≤x
  first : x≤t
  last : t≤z
  hi : z≤1
  total : x+t+z=a
  square : x^2+t^2+z^2=e
  noisy : |t-v|≤d

def put (S : Set ℝ) (d : ℝ) := sSup S-d

theorem put_bound {S : Set ℝ} (hx : x∈S) (h : ∀ y∈S, |y-x|≤2*d) :
    |x-put S d|≤d := by
  have hb : ∀ y∈S, y≤x+2*d := fun y hy => by linarith only [(abs_le.mp (h y hy)).2]
  have hl := le_csSup (show BddAbove S from ⟨x+2*d,hb⟩) hx
  have hr := csSup_le (show S.Nonempty from ⟨x,hx⟩) hb
  rw [put,abs_le]
  constructor <;> linarith only [hl,hr]

def bounded (S : Set ℝ) (d : ℝ) := min 1 (max 0 (put S d))

theorem bounded_safe {S : Set ℝ} (hx : x∈S) (hu : x∈Icc (0:ℝ) 1)
    (h : ∀ y∈S, |y-x|≤2*d) :
    x∈Icc (0:ℝ) 1 ∧ bounded S d∈Icc (0:ℝ) 1 ∧ |x-bounded S d|≤d := by
  have hb := put_bound hx h
  have hd := (abs_nonneg _).trans hb
  refine ⟨hu,⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩,?_⟩
  rw [bounded,min_def,max_def,abs_le]
  rw [abs_le] at hb
  split_ifs <;> constructor <;> linarith [hu.1,hu.2]

def synthetic (a e d v : ℝ) := [
  bounded {x | ∃ t z, Trace a e d v x t z} d,
  bounded {t | ∃ x z, Trace a e d v x t z} d,
  bounded {z | ∃ x t, Trace a e d v x t z} d]

theorem trace_diam (hu : Trace a e d v x t z) (hv : Trace a e d v y u w) :
    |x-y|≤2*d ∧ |t-u|≤2*d ∧ |z-w|≤2*d := by
  have ht : |t-u|≤2*d := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hu.noisy).1,(abs_le.mp hu.noisy).2,
      (abs_le.mp hv.noisy).1,(abs_le.mp hv.noisy).2]
  have hm := movement hu.first hu.last hv.first hv.last
    (hu.total.trans hv.total.symm) (hu.square.trans hv.square.symm)
  exact ⟨by linarith only [ht,hm,abs_nonneg (z-w)],ht,
    by linarith only [ht,hm,abs_nonneg (x-y)]⟩

theorem simulate (hu : Trace a e d v x t z) :
    Lobe.measured d [x,t,z] (synthetic a e d v) := by
  have hx := hu.lo
  have ht := hx.trans hu.first
  have hz := ht.trans hu.last
  have h₁ := hu.last.trans hu.hi
  rw [Lobe.measured,synthetic,List.forall₂_cons,List.forall₂_cons,List.forall₂_cons]
  refine ⟨bounded_safe ⟨t,z,hu⟩ ⟨hx,hu.first.trans h₁⟩ ?_,
    bounded_safe ⟨x,z,hu⟩ ⟨ht,h₁⟩ ?_,bounded_safe ⟨x,t,hu⟩ ⟨hz,hu.hi⟩ ?_,.nil⟩
  · rintro _ ⟨_,_,hv⟩
    exact (trace_diam hv hu).1
  · rintro _ ⟨_,_,hv⟩
    exact (trace_diam hv hu).2.1
  rintro _ ⟨_,_,hv⟩
  exact (trace_diam hv hu).2.2

end Kasumi.Buried.Moment.Higher.MedianHeat
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.put_bound
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.bounded_safe
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.trace_diam
#print axioms Kasumi.Buried.Moment.Higher.MedianHeat.simulate
