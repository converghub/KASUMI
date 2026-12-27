import BuriedFVComponents

/-! Exact support of the correlated error set for arbitrary linear combinations of the six signed contributions. -/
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

def functional (c q : Components) :=
  c.compression*q.compression + c.shock*q.shock + c.friction*q.friction +
    c.space*q.space + c.time*q.time + c.iterate*q.iterate

def probeCoeff (c : Components) := c.shock - c.compression
def baseCoeff (c : Components) := c.compression - c.space
def meanCoeff (c : Components) (r : ℝ) := baseCoeff c + r*probeCoeff c
def solverCoeff (c : Components) := c.space-c.time

def signedError (F N : ℝ) (c : Components) (r du dv dE : ℝ) :=
  F*(probeCoeff c*du+meanCoeff c r*dv)+N*solverCoeff c*dE

def worstError (F N : ℝ) (c : Components) (r eu ev eE : ℝ) :=
  F*(|probeCoeff c| *eu+|meanCoeff c r| *ev)+N*|solverCoeff c| *eE

theorem linear_error (a : Range) (N : ℕ) (H : List ℝ)
    (c : Components) (τ r u v E u' v' E' : ℝ) :
    functional c (reconstruct a N H τ r u v E) - functional c (reconstruct a N H τ r u' v' E') =
      signedError (factor a τ H.sum) N c r (u-u') (v-v') (E-E') := by
  simp only [functional,reconstruct,signedError,meanCoeff,baseCoeff,probeCoeff,solverCoeff]
  ring

variable {F N r eu ev eE du dv dE : ℝ}

theorem worst_bound (c : Components) (hF : 0 ≤ F) (hN : 0 ≤ N)
    (hu : |du| ≤ eu) (hv : |dv| ≤ ev) (he : |dE| ≤ eE) :
    |signedError F N c r du dv dE| ≤ worstError F N c r eu ev eE := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hF,abs_mul,abs_mul N,abs_of_nonneg hN]
  apply add_le_add _ (mul_le_mul_of_nonneg_left he (by positivity))
  apply mul_le_mul_of_nonneg_left _ hF
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hv (abs_nonneg _))

theorem signed_corner (x : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ z, |z| ≤ ε ∧ x*z = |x| *ε := by
  rcases le_total 0 x with hx|hx
  · exact ⟨ε,(abs_of_nonneg hε).le,by rw [abs_of_nonneg hx]⟩
  exact ⟨-ε,by rw [abs_neg,abs_of_nonneg hε],by rw [abs_of_nonpos hx]; ring⟩

theorem exact_worst (F N : ℝ) (c : Components) (r : ℝ)
    (hu : 0 ≤ eu) (hv : 0 ≤ ev) (he : 0 ≤ eE) :
    ∃ du dv dE, |du| ≤ eu ∧ |dv| ≤ ev ∧ |dE| ≤ eE ∧
      signedError F N c r du dv dE = worstError F N c r eu ev eE := by
  obtain ⟨u,h1,h2⟩ := signed_corner (probeCoeff c) hu
  obtain ⟨v,h3,h4⟩ := signed_corner (meanCoeff c r) hv
  obtain ⟨e,h5,h6⟩ := signed_corner (solverCoeff c) he
  refine ⟨u,v,e,h1,h3,h5,?_⟩
  rw [signedError,worstError,h2,h4,mul_assoc N,h6,mul_assoc N]

theorem exact_radius (c : Components) (r K : ℝ)
    (hF : 0 ≤ F) (hN : 0 ≤ N) (hu : 0 ≤ eu) (hv : 0 ≤ ev) (he : 0 ≤ eE) :
    (∀ du dv dE, |du| ≤ eu → |dv| ≤ ev → |dE| ≤ eE →
      |signedError F N c r du dv dE| ≤ K) ↔ worstError F N c r eu ev eE ≤ K := by
  constructor
  · intro h
    obtain ⟨u,v,e,h1,h2,h3,h4⟩ := exact_worst F N c r hu hv he
    rw [←h4]
    exact (le_abs_self _).trans (h u v e h1 h2 h3)
  exact fun h _ _ _ h1 h2 h3 => (worst_bound c hF hN h1 h2 h3).trans h

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.linear_error
#print axioms Kasumi.BuriedFV.worst_bound
#print axioms Kasumi.BuriedFV.signed_corner
#print axioms Kasumi.BuriedFV.exact_worst
#print axioms Kasumi.BuriedFV.exact_radius
