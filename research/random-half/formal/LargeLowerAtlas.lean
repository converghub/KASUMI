import LargeLowerReach

/-! Integer checks for the vertical and horizontal taper constraints. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset

structure Cert.Atlas where
  X : Bool → ℕ → ℕ
  Y : ℕ → ℕ
  R : Bool → ℕ
  T : Bool → ℕ
  z : ℕ
  e : ℕ
  g : ℕ
  S : ℕ
  D : ℕ
  E : ℕ
  n : ℕ
  lengths : ℕ → ℕ
  limit : Bool → ℕ → ℕ

namespace Cert.Atlas
variable {m h w : ℕ} [NeZero h] [NeZero w]
variable (A : Atlas) (hs : 0 < A.S) (hd : 0 < A.D) (he : 0 < A.E)

def layout (m h w : ℕ) : Layout Bool m h w where
  X j := interp A.D (A.X j)
  Y := interp A.E A.Y
  R j := (A.R j:ℝ)/A.S
  T j := (A.T j:ℝ)/A.S
  z := (A.z:ℝ)/A.S
  η := (A.e:ℝ)/A.S
  G := (A.g:ℝ)/A.S
  n := A.n
  guide j := mapGuide A.lengths (A.limit j) A.S

def discrepancy (h y : ℕ) :=
  delta (area A.Y h y * A.S) (2*A.E*A.e*y)

def testY (h y : ℕ) := decide (point A.Y h y ≤ A.E) &&
  decide (height A.Y h y ≤ A.E) && decide (A.discrepancy h y ≤ 2*A.E*A.g)

def M (w x : ℕ) := point (A.X true) w x + point (A.X false) w x
def B (w x : ℕ) := area (A.X true) w x + area (A.X false) w x
def U (w x : ℕ) := fee A.lengths (A.limit true) (A.X true) (A.R true) w x A.n +
  fee A.lengths (A.limit false) (A.X false) (A.R false) w x A.n
def V (w x : ℕ) := point (A.X true) w x * A.T true + point (A.X false) w x * A.T false

def testX (w x : ℕ) := decide (A.M w x ≤ A.D) &&
  decide (A.e*A.z*A.B w x + 2*A.S*A.U w x ≤ 2*A.D*A.S^2) &&
  decide (A.z*A.M w x*A.g + A.S*A.V w x ≤ A.D*A.S^2)

omit [NeZero h] in
theorem M_eq (x : ℕ) : (A.layout m h w).amp x = (A.M w x:ℝ)/A.D := by
  simp only [Layout.amp,Fintype.sum_bool,layout,point_eq,M,Nat.cast_add,add_div]

omit [NeZero h] in
theorem B_eq (x : ℕ) : (A.layout m h w).path x = (A.B w x:ℝ)/(2*A.D) := by
  simp only [Layout.path,Fintype.sum_bool,layout,area_eq,B,Nat.cast_add,add_div]

omit [NeZero h] in
theorem U_eq (x : ℕ) :
    (∑ j, ((A.layout m h w).guide j).limit ((A.layout m h w).R j) A.n ((A.layout m h w).X j) w x) =
      (A.U w x:ℝ)/(A.D*A.S) := by
  simp only [Fintype.sum_bool,layout,fee_eq,U,Nat.cast_add,add_div]

omit [NeZero h] in
theorem V_eq (x : ℕ) :
    (∑ j, Window.point ((A.layout m h w).X j) w x * (A.layout m h w).T j) =
      (A.V w x:ℝ)/(A.D*A.S) := by
  simp only [Fintype.sum_bool,layout,point_eq,V,Nat.cast_add,Nat.cast_mul,add_div,div_mul_div_comm]

include hs he in
omit [NeZero w] in
theorem dev_eq (y : ℕ) : |(A.layout m h w).deviation y| = (A.discrepancy h y:ℝ)/(2*A.E*A.S) := by
  simp only [Layout.deviation,layout,area_eq,discrepancy,delta_cast,Nat.cast_mul,Nat.cast_ofNat]
  rw [← abs_of_pos (by positivity : (0:ℝ)<2*A.E*A.S),← abs_div]
  congr 1
  field_simp
  ring

include hs he in
omit [NeZero w] in
theorem vertical (y : ℕ) (hy : A.testY h y = true) :
    Window.point (A.layout m h w).Y h y ≤ 1 ∧
    Window.height (A.layout m h w).Y h y ≤ 1 ∧
    |(A.layout m h w).deviation y| ≤ (A.layout m h w).G := by
  simp only [testY,Bool.and_eq_true,decide_eq_true_eq] at hy
  rw [A.dev_eq hs he]
  simp only [layout,point_eq,height_eq]
  refine ⟨(div_le_one (by positivity)).mpr (Nat.cast_le.mpr hy.1.1),
    (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hy.1.2),?_⟩
  have hi := (Nat.cast_le (α:=ℝ)).mpr hy.2
  push_cast at hi
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg A.S)]

include hs hd in
omit [NeZero h] in
theorem horizontal (x : ℕ) (hx : A.testX w x = true) :
    (A.layout m h w).amp x ≤ 1 ∧
    (A.layout m h w).η*(A.layout m h w).z*(A.layout m h w).path x +
      ∑ j, ((A.layout m h w).guide j).limit ((A.layout m h w).R j) A.n ((A.layout m h w).X j) w x ≤ 1 ∧
    (A.layout m h w).z*(A.layout m h w).amp x*(A.layout m h w).G +
      ∑ j, Window.point ((A.layout m h w).X j) w x * (A.layout m h w).T j ≤ 1 := by
  simp only [testX,Bool.and_eq_true,decide_eq_true_eq] at hx
  rw [A.M_eq,A.B_eq,A.U_eq,A.V_eq]
  simp only [layout]
  refine ⟨(div_le_one (by positivity)).mpr (Nat.cast_le.mpr hx.1.1),?_,?_⟩
  · have hi := (Nat.cast_le (α:=ℝ)).mpr hx.1.2
    push_cast at hi
    field_simp
    rw [div_le_one (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ A.D*A.S)]
  have hi := (Nat.cast_le (α:=ℝ)).mpr hx.2
  push_cast at hi
  field_simp
  rw [div_le_one (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ A.D*A.S)]

end Cert.Atlas

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Cert.Atlas.horizontal
#print axioms Kasumi.Grid.Large.Cert.Atlas.vertical
