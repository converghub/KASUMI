import SparseJoint
import MomentReciprocal

/-! A pressure family indexed by the upper endpoint, with separate sign classes for instrument responses and output targets. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

def chart (a : Range) (v : ℝ) : Range :=
  ⟨a.lo,max a.lo v,a.strong,le_max_left ..⟩
def arc (a : Range) (N : ℕ) (D : Jet) (v : ℝ) := extremum (chart a v) N D
def mass (a : Range) (N : ℕ) (v : ℝ) := amplitude (chart a v) N

structure Response (a : Range) (N : ℕ) (D : Jet) : Prop where
  smooth : Smooth a (N+2) D
  sign : ∀ x, Admits a x → 0≤D N x

structure Probe (a : Range) (N : ℕ) (D : Jet) : Prop extends Response a N D where
  slope : ∀ x, Admits a x → D (N+1) x≤0

structure Target (a : Range) (N : ℕ) (D : Jet) : Prop extends Response a N D where
  slope : ∀ x, Admits a x → 0≤D (N+1) x

theorem end_eq (h : Admits a v) : (chart a v).hi=v := max_eq_right h.1
theorem sub (h : Admits a v) : (chart a v).hi≤a.hi := (end_eq h).trans_le h.2
theorem exact_chart (h : b.lo=a.lo) : chart a b.hi=b := by
  have hu : a.lo≤b.hi := h ▸ b.valid
  unfold chart
  simp only [max_eq_right hu]
  cases b
  simp_all

theorem left (a : Range) : Admits a a.lo := ⟨le_rfl,a.valid⟩
theorem right (a : Range) : Admits a a.hi := ⟨a.valid,le_rfl⟩

theorem bare (hn : 2≤N) (a : Range) (D : Jet) : arc a N D a.lo=0 :=
  (collapsed (show (chart a a.lo).lo=(chart a a.lo).hi by simp [chart]) D (by omega : 0<N)).1

theorem mass_eq (N : ℕ) (h : Admits a v) : mass a N v=4*N*((v-a.lo)/4)^N := by
  rw [mass,amplitude,span,end_eq h]
  change 4*(N:ℝ)*(((v-a.lo)/2)/2)^N=_
  ring

theorem mass_le (N : ℕ) (h : Admits a v) (h' : Admits a w) (he : v≤w) :
    mass a N v≤mass a N w := by
  rw [mass_eq N h,mass_eq N h']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by linarith only [h.1]) (by linarith only [he]) _) (by positivity)

theorem heat (a : Range) (N : ℕ) : Target a N pole where
  smooth := pole_smooth _ _
  sign x h := by have hx := Buried.positive h;unfold pole;positivity
  slope x h := by have hx := Buried.positive h;unfold pole;positivity

end Kasumi.Buried.Moment.Higher
#print axioms Kasumi.Buried.Moment.Higher.end_eq
#print axioms Kasumi.Buried.Moment.Higher.sub
#print axioms Kasumi.Buried.Moment.Higher.exact_chart
#print axioms Kasumi.Buried.Moment.Higher.left
#print axioms Kasumi.Buried.Moment.Higher.right
#print axioms Kasumi.Buried.Moment.Higher.bare
#print axioms Kasumi.Buried.Moment.Higher.mass_eq
#print axioms Kasumi.Buried.Moment.Higher.mass_le
#print axioms Kasumi.Buried.Moment.Higher.heat
