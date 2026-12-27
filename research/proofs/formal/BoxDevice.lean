import BoxAdaptive

/-! Rational reports with a joint space/time displacement. The solver allowance is measured in total energy units. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

open BuriedFV BuriedFV.Method
variable {A : Buried.Range} {τ : List ℝ} {R : ℝ} {u₀ : Components}
variable (D₀ α₀ : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (B₀ : ℝ → ℝ) (y₀ : ℝ)
variable (H : Range P a b) (hI : inside A.lo A.hi P) (hτ : Schedule A τ)


variable {P₀ : List (Span ℚ)} {a₀ b₀ s₀ x₀ y₁ z₀ : ℚ}
variable {U : Limits ℚ} {T₀ : Jumps ℚ} {Z₀ : List ℚ}


variable {q₀ : QInput} {η₀ : ℚ} {o : Output}


structure Receipt where
  estimate : QTerms
  order : ℕ
  interval : QHeat
  solver : ℚ
  shift : ℚ
  exactRisk : ℚ
  loadRisk : ℚ
  bound : ℚ

def permitted (q : QInput) (P : List (Span ℚ)) (a b : ℚ) : Bool :=
  validInput q && ready P a b &&
    decide (P.length=q.count ∧ ∀ I∈P, q.lo≤I.lo ∧ I.hi≤q.hi)

structure Issuable (q : QInput) (P : List (Span ℚ)) (a b : ℚ) : Prop where
  valid : validInput q=true
  range : Range (boxes P) a b
  n : (boxes P).length=q.count
  subs : inside (asRange q valid).lo (asRange q valid).hi (boxes P)

theorem permit (q : QInput) (P : List (Span ℚ)) (a b : ℚ) :
    permitted q P a b=true ↔ Issuable q P a b := by
  simp only [permitted,Bool.and_eq_true,prepared,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hv,h⟩,hn,hi⟩
    refine ⟨hv,h,by simpa only [boxes,List.length_map] using hn,?_⟩
    simpa only [asRange,boxes,inside,List.forall_mem_map,liftSpan,Rat.cast_le] using hi
  intro H
  refine ⟨⟨H.valid,H.range⟩,?_,?_⟩
  · simpa only [boxes,List.length_map] using H.n
  simpa only [asRange,boxes,inside,List.forall_mem_map,liftSpan,Rat.cast_le] using H.subs

def shiftQ (u : QTerms) (e : ℚ) : QTerms :=
  { u with space := u.space+e, time := u.time-e }

def issue (q : QInput) (a b : ℚ) (o : Output) (n : ℕ) : Receipt :=
  let t := 4*q.steps.sum
  let z := qHeat q n
  let d := qUncertainty q z
  let j := tuneEnergy d (t*o.load-t*((a+b)/2))
  let w := qTerms q z (t*o.heat) (t*(o.load+3*q.count))
  let r := t*o.radius
  let l := t*((b-a)/2)
  ⟨shiftQ w j,n,z,d,j,r,l,max r (l+d)⟩

def midpointQ (q : QInput) (n : ℕ) :=
  q.count*(((qHeat q n).lower+(qHeat q n).upper)/2)

theorem midpointQ_cast (q : QInput) (hv : validInput q=true) (n : ℕ) :
    (midpointQ q n:ℝ)=q.count*BuriedFV.center n (asRange q hv) (qSteps q) := by
  have h := qHeat_cast q hv n
  simp [midpointQ,h.lower,h.upper,BuriedFV.center]

theorem moveQ (u : QTerms) (e : ℚ) : asTerms (shiftQ u e)=vary (asTerms u) e := by
  simp [asTerms,shiftQ,vary]

theorem tuneQ (η x : ℚ) : ((tuneEnergy η x:ℚ):ℝ)=tuneEnergy (η:ℝ) (x:ℝ) := by
  simp [tuneEnergy]

theorem roomQ (q : QInput) (hv : validInput q=true) (n : ℕ) :
    |q.count*changeExact (asRange q hv) (qSteps q).sum-(midpointQ q n:ℝ)|≤
    (qUncertainty q (qHeat q n):ℝ) := by
  rw [midpointQ_cast q hv,qUncertainty_cast q hv,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (center_bound (qSchedule q hv) n) (Nat.cast_nonneg _)

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.permit
#print axioms Kasumi.PressureBox.midpointQ_cast
#print axioms Kasumi.PressureBox.moveQ
#print axioms Kasumi.PressureBox.tuneQ
#print axioms Kasumi.PressureBox.roomQ
