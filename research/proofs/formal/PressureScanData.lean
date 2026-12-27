import PressureScanMemo

namespace Kasumi.PressureScan
open Cut Finset
open Buried Buried.Hermite

structure Data where
  n : ℕ
  lo : ℚ
  hi : ℚ
  s : ℚ
  t : ℚ
  ε : ℚ
  raw : ℕ → ℚ

def On (o : Data) (a : Buried.Range) := (o.lo : ℝ)=a.lo ∧ (o.hi : ℝ)=a.hi
noncomputable def realRow (u : ℕ → ℚ) (j : ℕ) : ℝ := u j

variable (o : Data) {a : Buried.Range} (h : On o a)

def T := 1/(32*(1+(o.lo+3)/(2*(o.lo-1))))
def waitTime := T o+o.s/2

def readQ : ℕ → ℚ
  | 0 => o.raw 0/4
  | m+1 => (o.raw (m+1)-o.raw m)/(2*waitTime o)-3*readQ m

def shifted (N : ℕ) (P : ℕ → ℚ) : ℕ → Held (ℕ → ℚ)
  | 0 => memo (N+1) P
  | m+1 =>
    let g := (shifted N P m).get
    memo (N-m) (fun k => -g (k+1)+(-3)*g k)

def powersQ :=
  let P := (memo (o.n+1) (readQ o)).get
  memo (o.n+1) (fun j => (shifted o.n P j).get 0)

def coefficients (P : ℕ → ℚ) : ℕ → Held (ℕ → ℚ)
  | 0 => ⟨(fun k => if k=0 then 1 else 0),1⟩
  | n+1 =>
    let v := (coefficients P n).get
    let c := -(∑ i ∈ range (n+1), P (n+1-i)*v i)/(n+1)
    memo (n+2) (fun k => if k=n+1 then c else v k)

def newtonRow := (coefficients (powersQ o).get o.n).get

theorem shifted_eq (N : ℕ) (P : ℕ → ℚ) (m k : ℕ) :
    ((shifted N P m).get k : ℝ) = translate (realRow P) m k := by
  induction m generalizing k with
  | zero => rw [shifted,memo_eq,translate]; rfl
  | succ m ih =>
    simp only [shifted,memo_eq,translate]
    push_cast
    rw [ih,ih]

include h
theorem window_exact : (T o : ℝ) = window a := by
  simp [T,window,speed,h.1]

theorem lag_exact : (waitTime o : ℝ) = lag a o.s := by
  simp [waitTime,window_exact o h,lag]

theorem read_exact (j : ℕ) : (readQ o j : ℝ)=decode a o.s (realRow o.raw) j := by
  induction j with
  | zero => simp [readQ,decode,realRow]
  | succ j ih => simp [readQ,decode,lag_exact o h,realRow,ih]

theorem power_exact (j : ℕ) :
    ((powersQ o).get j : ℝ) = shiftPowers (decode a o.s (realRow o.raw)) j := by
  simp only [powersQ,memo_eq,shifted_eq,shiftPowers]
  exact congrArg (fun u => translate u j 0) (funext (read_exact o h))

theorem coefficients_exact (n j : ℕ) :
    ((coefficients (powersQ o).get n).get j : ℝ) =
      table (shiftPowers (decode a o.s (realRow o.raw))) n j := by
  induction n generalizing j with
  | zero => by_cases he : j=0 <;> simp [coefficients,table,he]
  | succ n ih =>
    simp only [coefficients,memo_eq,table,update,convolution]
    split_ifs with he
    · subst j
      push_cast
      simp only [power_exact o h,ih]
    exact ih j

theorem row_exact : realRow (newtonRow o) = computed a o.n o.s (realRow o.raw) :=
  funext (coefficients_exact o h o.n)

end Kasumi.PressureScan
#print axioms Kasumi.PressureScan.shifted_eq
#print axioms Kasumi.PressureScan.window_exact
#print axioms Kasumi.PressureScan.lag_exact
#print axioms Kasumi.PressureScan.read_exact
#print axioms Kasumi.PressureScan.power_exact
#print axioms Kasumi.PressureScan.coefficients_exact
#print axioms Kasumi.PressureScan.row_exact
