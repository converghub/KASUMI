import GeneralSlideRates

/-! A space-time curl that vanishes at the initial time, the moving
interface and all six side walls of a box translating with that interface.
No impulse is added at the sheet. -/
noncomputable section
namespace Kasumi.General.BoxPulse
open Coupled

def profile (r : ℝ) := r^2 * (1 - r^2)^2
def slope (r : ℝ) := 2*r * (1-r^2) * (1-3*r^2)
def width (a : ℝ) (x : X) := a * (1 - (x 2)^2) * (1 - (x 3)^2)

/-- J = (∂₁ψ, -∂₀ψ, 0, 0) for ψ = t² profile(x₁-st) width. -/
def pulse (s a : ℝ) : Current :=
  ![fun x => width a x * ((x 0)^2 * slope (Slide.distance s x)),
    fun x => width a x * (s * ((x 0)^2 * slope (Slide.distance s x)) -
      2*x 0 * profile (Slide.distance s x)), fun _ => 0, fun _ => 0]

def data (s : ℝ) (x : X) : Prop :=
  x 0 = 0 ∨ Slide.distance s x = 0 ∨ (Slide.distance s x)^2 = 1 ∨
    (x 2)^2 = 1 ∨ (x 3)^2 = 1

variable (s a : ℝ) (x : X)

theorem at_data (h : data s x) (k : Slot) : pulse s a k x = 0 := by
  rcases h with h|h|h|h|h <;> fin_cases k <;>
    simp [pulse, width, slope, profile, h]

theorem regular (k : Slot) : ContDiff ℝ 1 (pulse s a k) := by
  have co (i : Slot) : ContDiff ℝ 1 (fun x : X => x i) := contDiff_apply ℝ ℝ i
  have con (c : ℝ) : ContDiff ℝ 1 (fun _ : X => c) := contDiff_const
  have r := (co 1).sub ((con s).mul (co 0))
  have w := ((con a).mul ((con 1).sub ((co 2).pow 2))).mul ((con 1).sub ((co 3).pow 2))
  have p := (r.pow 2).mul (((con 1).sub (r.pow 2)).pow 2)
  have g := (((con 2).mul r).mul ((con 1).sub (r.pow 2))).mul
    ((con 1).sub ((con 3).mul (r.pow 2)))
  have h := ((co 0).pow 2).mul g
  fin_cases k
  · exact w.mul h
  · exact w.mul (((con s).mul h).sub (((con 2).mul (co 0)).mul p))
  · exact con 0
  · exact con 0

theorem profile_derivative {f : ℝ → ℝ} {v : ℝ} (h : HasDerivAt f v 0) :
    HasDerivAt (fun t => profile (f t)) (slope (f 0) * v) 0 := by
  convert (h.pow 2).mul (((h.pow 2).const_sub (1:ℝ)).pow 2) using 1
  unfold slope
  ring

theorem slope_derivative {f : ℝ → ℝ} {v : ℝ} (h : HasDerivAt f v 0) :
    HasDerivAt (fun t => slope (f t)) ((2 - 24 * (f 0)^2 + 30 * (f 0)^4) * v) 0 := by
  convert ((h.const_mul 2).mul ((h.pow 2).const_sub 1)).mul
    (((h.pow 2).const_mul 3).const_sub 1) using 1
  ring

theorem transverse (k : Slot) (h : k = 0 ∨ k = 1) :
    HasDerivAt (fun t => width a (ray k x t)) (0 : ℝ) 0 := by
  have d := ((((Slide.coordinate x k 2).pow 2).const_sub 1).const_mul a).mul
    (((Slide.coordinate x k 3).pow 2).const_sub 1)
  rcases h with rfl|rfl <;> simpa +decide [width, basis, Pi.single_apply] using d

theorem solenoidal : divergence (pulse s a) x = 0 := by
  have d (k : Slot) := along ((regular s a k).differentiable le_rfl x) k
  have e (k) := ((Slide.coordinate x k 0).pow 2).mul
    (slope_derivative (Slide.distance_rate s x k))
  have h₀ := (d 0).unique ((transverse a x 0 (.inl rfl)).mul (e 0))
  have h₁ := (d 1).unique ((transverse a x 1 (.inr rfl)).mul
    (((e 1).const_mul s).sub (((Slide.coordinate x 1 0).const_mul 2).mul
      (profile_derivative (Slide.distance_rate s x 1)))))
  have h₂ := (d 2).unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  have h₃ := (d 3).unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  rw [divergence, Fin.sum_univ_four, h₀, h₁, h₂, h₃]
  simp +decide [ray_zero, basis, Pi.single_apply]
  ring

def probe (s : ℝ) : X := ![1, s + 1/2, 0, 0]

theorem reading : pulse s a 0 (probe s) = a * (3/16) := by
  change a * (1-(0:ℝ)^2) * (1-(0:ℝ)^2) * (1^2 * slope (s+1/2-s*1)) = _
  unfold slope
  ring

end Kasumi.General.BoxPulse
#print axioms Kasumi.General.BoxPulse.at_data
#print axioms Kasumi.General.BoxPulse.regular
#print axioms Kasumi.General.BoxPulse.profile_derivative
#print axioms Kasumi.General.BoxPulse.slope_derivative
#print axioms Kasumi.General.BoxPulse.transverse
#print axioms Kasumi.General.BoxPulse.solenoidal
#print axioms Kasumi.General.BoxPulse.reading
