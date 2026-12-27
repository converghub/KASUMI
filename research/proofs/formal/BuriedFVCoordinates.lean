import BuriedFVCertificate

/-! Simultaneous component bounds retain exact cancellation of the time and spatial solver errors. -/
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

structure Enclosure (exact estimated : Components) (F r eu ev eE : ℝ) : Prop where
  compression : |exact.compression-estimated.compression| ≤ F*(eu+|1-r| *ev)
  shock : |exact.shock-estimated.shock| ≤ F*(eu+|r| *ev)
  friction : exact.friction=estimated.friction
  space : |exact.space-estimated.space| ≤ F*ev+eE
  time : |exact.time-estimated.time| ≤ eE
  iterate : exact.iterate=estimated.iterate
  coupled : |(exact.space+exact.time)-(estimated.space+estimated.time)| ≤ F*ev
  closure : closeSum exact=closeSum estimated

theorem coordinates {q r : Components} {F N w eu ev eE : ℝ}
    (hh : ∀ c, |functional c q-functional c r| ≤ worstError F N c w eu ev eE) :
    Enclosure q r F w eu ev (N*eE) := by
  constructor
  · simpa [functional,worstError,probeCoeff,meanCoeff,baseCoeff,solverCoeff,sub_eq_add_neg]
      using hh ⟨1,0,0,0,0,0⟩
  · simpa [functional,worstError,probeCoeff,meanCoeff,baseCoeff,solverCoeff]
      using hh ⟨0,1,0,0,0,0⟩
  · simpa [functional,worstError,probeCoeff,meanCoeff,baseCoeff,solverCoeff,sub_eq_zero]
      using hh ⟨0,0,1,0,0,0⟩
  · simpa [functional,worstError,probeCoeff,meanCoeff,baseCoeff,solverCoeff]
      using hh ⟨0,0,0,1,0,0⟩
  · simpa [functional,worstError,probeCoeff,meanCoeff,baseCoeff,solverCoeff]
      using hh ⟨0,0,0,0,1,0⟩
  · simpa [functional,worstError,probeCoeff,meanCoeff,baseCoeff,solverCoeff,sub_eq_zero]
      using hh ⟨0,0,0,0,0,1⟩
  · simpa [functional,worstError,probeCoeff,meanCoeff,baseCoeff,solverCoeff]
      using hh ⟨0,0,0,1,1,0⟩
  simpa [functional,worstError,probeCoeff,meanCoeff,baseCoeff,solverCoeff,sub_eq_zero,closeSum]
    using hh ⟨1,1,1,1,1,1⟩

def degree (a : Range) (N : ℕ) (η : ℝ) := depth a (η/(N+1:ℝ))

variable (w : Schedule a H)
include w
theorem train_precision (N : ℕ) {η : ℝ} (hη : 0 < η) :
    N*spreadE (degree a N η) a H < η/2 := by
  have hp : (0:ℝ) < N+1 := by positivity
  have h1 := requested_width w (div_pos hη hp)
  have h2 := (abs_nonneg _).trans (center_bound w (degree a N η))
  rw [lt_div_iff₀ hp] at h1
  unfold spreadE degree at h2 ⊢
  linarith only [h1,h2]

theorem enclosure (n : ℕ) {τ r u v eu ev : ℝ} (hτ : 0 ≤ τ)
    (hu : |sample D b y α T τ r-u| ≤ eu) (hv : |meanExcess D b y α T τ-v| ≤ ev) :
    Enclosure (exactTerms D α L hL b y T H)
      (estimator n a T.points.length H τ r u v) (factor a τ H.sum) r eu ev
      (T.points.length*spreadE n a H) :=
  coordinates (fun c => joint_bound D α L hL b y T n w hτ c hu hv)

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.coordinates
#print axioms Kasumi.BuriedFV.train_precision
#print axioms Kasumi.BuriedFV.enclosure
