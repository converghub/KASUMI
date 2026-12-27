import BuriedFVFullState

/-! Executable rational kernel. Five rational registers suffice for the coefficient recurrence. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord


structure QSeries where
  coeff : ℚ
  next : ℚ
  last : ℚ
  power : ℚ
  value : ℚ
  deriving Repr

def seriesStep (x : ℚ) (n : ℕ) (q : QSeries) : QSeries :=
  ⟨q.next,q.last,((n+1:ℚ)*q.next+2*q.coeff)/(n+3:ℚ),q.power*x,q.value+q.next*(q.power*x)⟩

def seriesAt (x : ℚ) : ℕ → QSeries
  | 0 => ⟨1,0,0,1,1⟩
  | n+1 => seriesStep x n (seriesAt x n)

def kernelAt (n : ℕ) (x : ℚ) : ℚ × ℚ :=
  let q := seriesAt x n
  let lo := (1-x)*q.value/(1+x)
  (lo,lo+q.power*x/(1+x))

structure Tracks (x : ℚ) (n : ℕ) (q : QSeries) : Prop where
  coeff : (q.coeff:ℝ)=c n
  next : (q.next:ℝ)=c (n+1)
  last : (q.last:ℝ)=c (n+2)
  power : (q.power:ℝ)=(x:ℝ)^n
  value : (q.value:ℝ)=poly n x

theorem series_cast (x : ℚ) (n : ℕ) : Tracks x n (seriesAt x n) := by
  induction n with
  | zero => constructor <;> norm_num [seriesAt,c,poly]
  | succ n ih =>
    rw [seriesAt]
    refine ⟨ih.next,ih.last,?_,?_,?_⟩
    · change (↑(((n+1:ℚ)*(seriesAt x n).next+2*(seriesAt x n).coeff)/(n+3:ℚ)):ℝ)=c (n+3)
      rw [c]
      push_cast
      rw [ih.coeff,ih.next]
    · simp only [seriesStep,Rat.cast_mul,ih.power,pow_succ]
    simp only [seriesStep,Rat.cast_add,Rat.cast_mul,ih.power,ih.value,ih.next,poly,pow_succ]

theorem kernel_cast (x : ℚ) (n : ℕ) :
    ((kernelAt n x).1:ℝ)=rational n 0 x ∧ ((kernelAt n x).2:ℝ)=rational n 1 x := by
  obtain ⟨_,_,_,h1,h2⟩ := series_cast x n
  simp only [kernelAt,rational,numerator,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,
    Rat.cast_one,h1,h2,pow_succ]
  constructor <;> ring

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.series_cast
#print axioms Kasumi.BuriedFV.kernel_cast
