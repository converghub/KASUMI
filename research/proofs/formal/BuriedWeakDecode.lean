import BuriedWeakObserve

/-! Pressure recovery and projection onto the prescribed range. Neither the pressure nor the signal has to be rounded to a discrete set. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

variable (L : I → ℝ) (i : I)

def fromSignal (s : ℝ) := 2*(s+L i)/j i - 1
def projectPressure (a : Range) (q : ℝ) := max a.lo (min a.hi q)
def recovered (a : Range) (s : ℝ) := projectPressure a (fromSignal L i s)
def recoveredHeat (a : Range) (s : ℝ) := irreversible i (recovered L i a s)
def recoveredWork (a : Range) (s : ℝ) := reversible L i (recovered L i a s)

theorem output_left (s : ℝ) : output L i (fromSignal L i s) = s := by
  have hj := SlipShock.j_pos i
  unfold output fromSignal
  field_simp

theorem output_right (p : ℝ) : fromSignal L i (output L i p) = p := by
  have hj := SlipShock.j_pos i
  unfold output fromSignal
  field_simp
  ring

theorem project_in (a : Range) (q : ℝ) : Admits a (projectPressure a q) :=
  ⟨le_max_left _ _,max_le a.valid (min_le_left _ _)⟩

theorem project_fix (h : Admits a p) : projectPressure a p = p := by
  rw [projectPressure,min_eq_right h.2,max_eq_right h.1]

theorem recover_exact (h : Admits a p) : recovered L i a (output L i p) = p := by
  rw [recovered,output_right,project_fix h]

theorem project_error (h : Admits a p) (q : ℝ) :
    |projectPressure a q-p| ≤ |q-p| := by
  rcases le_total q a.lo with lo|lo
  · rw [projectPressure,min_eq_right (lo.trans a.valid),max_eq_left lo,
      abs_of_nonpos (sub_nonpos.mpr h.1),abs_of_nonpos (sub_nonpos.mpr (lo.trans h.1))]
    linarith
  rcases le_total a.hi q with hi|hi
  · rw [projectPressure,min_eq_left hi,max_eq_right a.valid,abs_of_nonneg (sub_nonneg.mpr h.2),
      abs_of_nonneg (sub_nonneg.mpr (h.2.trans hi))]
    linarith
  rw [project_fix (show Admits a q from ⟨lo,hi⟩)]

theorem pressure_error (h : Admits a p) (s : ℝ) :
    |recovered L i a s-p| ≤ 2*|s-output L i p|/j i := by
  have hj := SlipShock.j_pos i
  have he : fromSignal L i s-p = 2*(s-output L i p)/j i := by
    unfold output fromSignal
    field_simp
    ring
  refine (project_error h (fromSignal L i s)).trans ?_
  rw [he,abs_div,abs_mul,abs_of_pos hj,abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem output_error (h : Admits a p) (s : ℝ) :
    |output L i (recovered L i a s)-output L i p| ≤ |s-output L i p| := by
  have hj := SlipShock.j_pos i
  have e (q : ℝ) : |output L i q-output L i p| = (j i/2)*|q-p| := by
    rw [show output L i q-output L i p = j i/2*(q-p) by unfold output; ring,
      abs_mul,abs_of_pos (half_pos hj)]
  rw [e]
  calc
    _ ≤ (j i/2)*|fromSignal L i s-p| :=
      mul_le_mul_of_nonneg_left (project_error h _) (half_pos hj).le
    _ = _ := by rw [←e,output_left]

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.output_left
#print axioms Kasumi.BuriedWeak.output_right
#print axioms Kasumi.BuriedWeak.project_in
#print axioms Kasumi.BuriedWeak.project_fix
#print axioms Kasumi.BuriedWeak.recover_exact
#print axioms Kasumi.BuriedWeak.project_error
#print axioms Kasumi.BuriedWeak.pressure_error
#print axioms Kasumi.BuriedWeak.output_error
