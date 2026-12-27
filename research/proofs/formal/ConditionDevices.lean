import ConditionKernel

/-! Each input channel is a calibrated nonnegative power about a pressure origin, with its own time, reading and error. Low degrees are not discarded. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open Buried.Moment Buried.Moment.Higher

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}

structure Device where
  degree : ℕ
  origin : ℚ
  time : ℚ
  center : ℚ
  error : ℚ
  deriving Repr

structure Basis (o : Data) (a : Range) : Prop where
  model : On o a
  length : 2≤o.n
  sample : 0≤(o.s:ℝ)
  count : realRow o.raw 0=4*(o.n:ℝ)

def Okay (a : Range) (P : List Device) :=
  ∀ f ∈ P, (f.origin:ℝ)≤a.lo ∧ (f.time:ℝ)∈Set.Icc 0 (window a) ∧ 0≤f.error

def peak : List Device → ℕ
  | [] => 0
  | b::P => max b.degree (peak P)

def encode (N : ℕ) (arr : Array Pol) (f : Device) : Band :=
  let u := (-1:ℚ)^N*f.center
  ⟨poly arr N f.degree f.origin,u-f.error,u+f.error⟩

def encoded (o : Data) (P : List Device) (f : Device) :=
  encode o.n (bank o.n (newtonRow o) (peak P)) f

def tests (o : Data) (P : List Device) :=
  let arr := bank o.n (newtonRow o) (peak P)
  P.map (encode o.n arr)

def Pinned (o : Data) (A : Train a) (x : ℝ) :=
  A.points.length=o.n ∧ ∀ j, coeffs A.points j=put o.n (realRow (newtonRow o)) x j

def Match (A : Train a) (f : Device) :=
  |testSum A.points (fun p => (p-(f.origin:ℝ))^f.degree)-f.center|≤f.error

variable {o : Data} {P : List Device} {f : Device}

theorem as_list (o : Data) (P : List Device) : tests o P=P.map (encoded o P) := rfl

theorem bounded (hf : f∈P) : f.degree≤peak P := by
  induction P with
  | nil => contradiction
  | cons b P ih =>
    rw [peak]
    rcases List.mem_cons.mp hf with rfl|h
    · exact le_max_left _ _
    exact (ih h).trans (le_max_right _ _)

theorem observe (ha : Pinned o A x) (hf : f∈P) :
    E (encoded o P f).p x=testSum A.points (power o.n f.degree f.origin 0) :=
  response A ha.1 ha.2 _ (bounded hf)

theorem signal_exact (ha : Pinned o A x) (hf : f∈P) :
    Holds (encoded o P f) x ↔ Match A f := by
  rw [Holds,observe ha hf,power_zero,test_scale]
  simp only [Set.mem_Icc,encoded,encode,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,
    Rat.cast_neg,Rat.cast_one]
  rw [Match]
  have he (u : ℝ) : |u|=|(-1:ℝ)^o.n*u| := by simp [abs_mul,abs_pow]
  rw [he _,abs_le,mul_sub]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith only [hl,hu]

theorem readings (ha : Pinned o A x) (P : List Device) :
    (∀ b ∈ tests o P, Holds b x) ↔ ∀ f ∈ P, Match A f := by
  rw [as_list,List.forall_mem_map]
  exact forall_congr' fun _ => forall_congr' fun hf => signal_exact ha hf

end Kasumi.Condition
#print axioms Kasumi.Condition.as_list
#print axioms Kasumi.Condition.bounded
#print axioms Kasumi.Condition.observe
#print axioms Kasumi.Condition.signal_exact
#print axioms Kasumi.Condition.readings
