import BuriedFVRatProbe

/-! A checked executable which uses no pressure samples and approaches the optimal joint prior risk. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

variable (b : ℝ → ℝ) (y : ℝ) (T : Train a)

def qFloor (q : QInput) := q.count*(2*q.steps.sum*(q.hi-q.lo))
def priorS (q : QInput) :=
  let Z : ℚ → ℚ := fun p : ℚ => 4*((p-1)^2/(p+3))*q.steps.sum
  (q.count:ℚ)*((Z q.lo+Z q.hi)/2)
def priorG (q : QInput) :=
  let G : ℚ → ℚ := fun p : ℚ => 4*(p+3)*q.steps.sum
  (q.count:ℚ)*((G q.lo+G q.hi)/2)
def priorQ (q : QInput) (η : ℚ) := solveQ q η (priorS q) (priorG q)

theorem prior_direct (n : ℕ) (a : Range) (N : ℕ) (H : List ℝ) :
    direct n a N H (N*avgEnds a shockHeat H.sum) (N*avgEnds a actual H.sum) =
      prior n a N H := by
  simp only [direct,assemble,prior,avgEnds,shockHeat,actual,workHeat]
  congr 1 <;> ring

variable {q : QInput} {η : ℚ} {out : QReport}
theorem floor_cast (hv : validInput q = true) :
    (qFloor q:ℝ)=floorRisk (asRange q hv) q.count (qSteps q).sum := by
  rw [qFloor,floorRisk]
  push_cast
  rfl

theorem priorQ_verified (h : priorQ q η = some out) :
    ∃ hv : validInput q = true,
      Certified q (asRange q hv) η (priorS q) (priorG q) out ∧
      asTerms out.terms=prior out.order (asRange q hv) q.count (qSteps q) := by
  obtain ⟨hv,he⟩ := solveQ_verified h
  refine ⟨hv,he,?_⟩
  rw [he.estimate,←prior_direct,priorS,priorG,avgEnds,avgEnds,shockHeat,shockHeat,
    actual,actual,rate,rate]
  push_cast
  rfl

theorem priorQ_bound (h : priorQ q η = some out) :
    ∃ hv : validInput q = true, ∀ T : Train (asRange q hv), T.points.length=q.count →
      Within ((qFloor q:ℝ)+out.solverRadius)
        (exactTerms D α L hL b y T (qSteps q)) (asTerms out.terms) := by
  obtain ⟨hv,he,hr⟩ := priorQ_verified h
  refine ⟨hv,?_⟩
  intro S hn
  rw [hr,he.width,floor_cast hv,←hn]
  exact prior_max (allowed_time he.schedule).1 (mul_nonneg (Nat.cast_nonneg _)
      ((abs_nonneg _).trans (center_bound he.schedule _)))
    (prior_certificate D α L hL b y S he.schedule out.order) le_rfl

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.prior_direct
#print axioms Kasumi.BuriedFV.floor_cast
#print axioms Kasumi.BuriedFV.priorQ_verified
#print axioms Kasumi.BuriedFV.priorQ_bound
