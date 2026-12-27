import TransferCycle

/-! The exact heat gap uses rational arithmetic at every rational interval, including a collapsed interval. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {B C d r t : ℝ}

def heatGap {R : Type} [_root_.Field R] (N : ℕ) (b d : R) :=
  4*(N:R)*d^N/(b*(b+4*d)*(state b d N).1)

theorem rescale (hd : d ≠ 0) (B : ℝ) (N : ℕ) :
    d*(state B d N).1=d^N*(state (B/d) 1 N).1 ∧
    (state B d N).2=d^N*(state (B/d) 1 N).2 := by
  induction N with
  | zero => simp [state]
  | succ n ih =>
    rw [state,state,pow_succ]
    dsimp only
    rw [ih.1,ih.2,one_mul,one_mul]
    constructor
    · ring
    field_simp
    ring

theorem homogeneous (hd : d ≠ 0) (B : ℝ) (N : ℕ) :
    heatGap N B d=4*N/(B*result (B/d) N) := by
  have he : B*(B+4*d)*(state B d N).1=B*result (B/d) N*d^N := by
    rw [result,show B+4*d=(B/d+4)*d by field_simp]
    rw [mul_assoc B, mul_assoc (B/d+4),(rescale hd B N).1]
    ring
  rw [heatGap,he,mul_div_mul_right _ _ (pow_ne_zero _ hd)]

theorem exact_gap (hn : 2≤N) (a : Range) :
    splitRate a N=heatGap N (base a) (depthOf a) := by
  rcases a.valid.eq_or_lt with hh|hh
  · rw [←pole_value hn,(collapsed hh pole (by omega : 0<N)).1]
    simp [heatGap,depthOf,hh,zero_pow (by omega : N≠0)]
  rw [homogeneous (depth_pos hh).ne',transform hh]

theorem cutoff_value (hn : 2≤N) (hv : Admits a v) :
    splitRate (chart a v) N=heatGap N (base a) ((v-a.lo)/4) := by
  rw [exact_gap hn,depthOf,end_eq hv]
  rfl

end Kasumi.Buried.Moment.Higher.Transfer
#print axioms Kasumi.Buried.Moment.Higher.Transfer.rescale
#print axioms Kasumi.Buried.Moment.Higher.Transfer.homogeneous
#print axioms Kasumi.Buried.Moment.Higher.Transfer.exact_gap
#print axioms Kasumi.Buried.Moment.Higher.Transfer.cutoff_value
