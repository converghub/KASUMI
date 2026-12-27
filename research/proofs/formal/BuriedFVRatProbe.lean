import BuriedFVRatSolver

/-! Rational observation wrapper and verified signed intervals, including the measurement noise. -/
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

def qFactor (q : QInput) (τ : ℚ) := 2*q.steps.sum/(qWindow q+τ/2)
def qShock (q : QInput) (τ r u v : ℚ) := qFactor q τ*(u+r*v)
def qGross (q : QInput) (τ v : ℚ) := qFactor q τ*v

def readQ (q : QInput) (η τ r u v : ℚ) : Option QReport :=
  if 0 ≤ τ ∧ τ ≤ qWindow q then solveQ q η (qShock q τ r u v) (qGross q τ v)
  else none

theorem as_direct (n : ℕ) (a : Range) (N : ℕ) (H : List ℝ) (τ r u v : ℝ) :
    direct n a N H (factor a τ H.sum*(u+r*v)) (factor a τ H.sum*v) =
      estimator n a N H τ r u v := by
  simp only [direct,assemble,estimator,reconstruct]
  congr 1
  ring

variable {q : QInput} {η τ r u v : ℚ} {out : QReport}
theorem readQ_verified (h : readQ q η τ r u v = some out) :
    ∃ hv : validInput q = true, (τ:ℝ) ∈ Icc 0 (window (asRange q hv)) ∧
      Certified q (asRange q hv) η (qShock q τ r u v) (qGross q τ v) out ∧
      asTerms out.terms =
        estimator out.order (asRange q hv) q.count (qSteps q) τ r u v := by
  unfold readQ at h
  split at h
  · rename_i ht
    obtain ⟨hv,he⟩ := solveQ_verified h
    refine ⟨hv,⟨by exact_mod_cast ht.1,?_⟩,he,?_⟩
    · rw [←qWindow_cast]
      exact_mod_cast ht.2
    have hf : (qFactor q τ:ℝ)=factor (asRange q hv) τ (qSteps q).sum := by
      rw [qFactor,factor,lag]
      push_cast
      rw [qWindow_cast q hv]
      rfl
    rw [he.estimate,qShock,qGross]
    push_cast
    rw [hf,as_direct]
  contradiction

theorem readQ_enclosure (h : readQ q η τ r u v = some out) :
    ∃ hv : validInput q = true, ∀ T : Train (asRange q hv), T.points.length=q.count →
      ∀ eu ev : ℝ, |sample D b y α T τ r-u| ≤ eu → |meanExcess D b y α T τ-v| ≤ ev →
        Enclosure (exactTerms D α L hL b y T (qSteps q)) (asTerms out.terms)
          (factor (asRange q hv) τ (qSteps q).sum) r eu ev out.solverRadius := by
  obtain ⟨hv,ht,he,hr⟩ := readQ_verified h
  refine ⟨hv,?_⟩
  intro S hn eu ev hu hw
  rw [hr,he.width,←hn]
  exact enclosure D α L hL b y S he.schedule out.order ht.1 hu hw

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.as_direct
#print axioms Kasumi.BuriedFV.readQ_verified
#print axioms Kasumi.BuriedFV.readQ_enclosure
