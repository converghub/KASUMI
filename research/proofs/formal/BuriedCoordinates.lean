import BuriedObserve

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
open intervalIntegral
open MovingPatch
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D : ℝ) (b : ℝ → ℝ) (y α r : ℝ) (hr : r^2=1)
    (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
variable (i : I)
variable (F G P : ℝ → ℝ) (hf : Continuous F)

def leftMass (a : Range) (p t : ℝ) := compressed p*core a p t
def rightMass (a : Range) (p t : ℝ) :=
  leftMass a p t+upstream p*(meet a p t-core a p t)

include hf
theorem measure_core (t : ℝ) :
    sectionOf D b y t r (sensor i F G P) (middle h α) 0 (core a p t) =
      j i*transverseMass F α r (b y) 0 (leftMass a p t) +
      core a p t * (G D*(j i*compressed p)+P (j i*p)) := by
  have hh := along_mass D b y α r i F G P hf (middle h α) t 0 (core a p t) 0 (b y)
    (fun z => compressed p*z)
    (by intro z; simpa [middle,quiet] using (hasDerivAt_id' z).const_mul (compressed p))
    (fun _ => rfl) (by intro z; simp [middle,quiet]; ring) rfl rfl
  simpa [middle,quiet,leftMass] using hh

theorem measure_inlet (t : ℝ) :
    sectionOf D b y t r (sensor i F G P) (inlet h α r) (core a p t) (meet a p t) =
      j i*transverseMass F α r (b y) (leftMass a p t) (rightMass a p t) +
      (meet a p t-core a p t) * (G (D-r)*(j i*upstream p)+P (j i)) := by
  have hh := along_mass D b y α r i F G P hf (inlet h α r) t (core a p t) (meet a p t)
    (-r) (b y) (fun z => leftMass a p t+upstream p*(z-core a p t))
    (by intro z; simpa [inlet,quiet] using
      (((hasDerivAt_id' z).sub_const (core a p t)).const_mul (upstream p)).const_add (leftMass a p t))
    (fun _ => rfl) (by
      intro z
      simp only [inlet,quiet,leftMass]
      rw [expansion a p t]
      linear_combination α*r*t*(mass_jump h).1 - α*r*t*(mass_jump h).2) rfl rfl
  simpa [inlet,quiet,rightMass,sub_eq_add_neg] using hh

include h in
theorem measure_guard (t : ℝ) :
    sectionOf D b y t r (sensor i F G P) (buffer a α r) (meet a p t) (outer t) =
      j i*transverseMass F α r (b y) (rightMass a p t) (load a) +
      (outer t-meet a p t) * (G (D-r)*(j i*guard a)+P (j i)) := by
  have hh := along_mass D b y α r i F G P hf (buffer a α r) t (meet a p t) (outer t)
    (-r) (b y) (fun z => rightMass a p t+guard a*(z-meet a p t))
    (by intro z; simpa [buffer,quiet] using
      (((hasDerivAt_id' z).sub_const (meet a p t)).const_mul (guard a)).const_add (rightMass a p t))
    (fun _ => rfl) (by
      intro z
      simp only [buffer,quiet,rightMass,leftMass]
      have hj := junction h t
      unfold outer at hj
      linear_combination -α*r*hj) rfl rfl
  have hv : rightMass a p t+guard a*(outer t-meet a p t) = load a := junction h t
  simp only [hv] at hh
  simpa [buffer,quiet,sub_eq_add_neg] using hh

end Kasumi.Buried
#print axioms Kasumi.Buried.measure_core
#print axioms Kasumi.Buried.measure_inlet
#print axioms Kasumi.Buried.measure_guard
