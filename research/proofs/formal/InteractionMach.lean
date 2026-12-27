import InteractionTraces

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}


open Real
variable (h : Admits a p) (D B z α r : ℝ) (hr : r^2=1) (i : I)

def labSq (t : ℝ) (i : I) := speedMach (before (t:=t) h D B z α r i)^2
def postSq (t : ℝ) (i : I) := speedMach (after (t:=t) h D B z α r i)^2
def factorIn (p : ℝ) := upstream p/2
def factorOut (p : ℝ) := compressed p/(2*p)

include h in
theorem in_pos : 0 < factorIn p := div_pos (rho_pre (strong h)) (by norm_num)

include h in
theorem out_pos : 0 < factorOut p := div_pos (rho_post (strong h))
  (mul_pos (by norm_num) (Buried.positive h))

theorem speed_sq (q : State V) : speedMach q ^ 2 = (∑ k, q.v k^2)*q.ρ/(2*q.p) :=
  sq_sqrt (div_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) q.density.le)
    (mul_nonneg (by norm_num) q.pressure.le))

theorem lab_formula (t : ℝ) :
    labSq h D B z α r t i = factorIn p *
      ((D-r)^2+(B+s i*commonY a p t r)^2+(commonZ (t:=t) h z α r)^2) := by
  rw [labSq,same_before,speed_sq]
  simp only [pre,state,factorIn,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two]
  have hj := SlipShock.j_pos i
  have hh := thin_pos t
  field_simp
  ring

include hr in
theorem post_formula (t : ℝ) :
    postSq h D B z α r t i = factorOut p *
      (D^2+(B+s i*commonY a p t r)^2+(commonZ (t:=t) h z α r)^2) := by
  rw [postSq,same_after h D B z α r hr,speed_sq]
  simp only [post,state,factorOut,Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two]
  have hj := SlipShock.j_pos i
  have hh := thin_pos t
  have hp := Buried.positive h
  field_simp
  ring

include hr
theorem drift_formula (t : ℝ) :
    postSq h D B z α r t i/factorOut p - labSq h D B z α r t i/factorIn p = 2*D*r-1 := by
  rw [post_formula h D B z α r hr i,lab_formula,
    mul_div_cancel_left₀ _ (out_pos h).ne',mul_div_cancel_left₀ _ (in_pos h).ne']
  linear_combination -hr

include h in
theorem amplitude (ht : t ∈ times a) : 0 < commonY a p t r ^ 2 := by
  have hh := cold_floor h ht (preT_pos h) (preT_bound h)
  rw [commonY,mul_pow,hr,one_mul,sq_sqrt (by linarith only [hh])]
  linarith only [hh]

omit hr
theorem curvature (t : ℝ) :
    labSq h D B z α r t 0 + labSq h D B z α r t 2 - 2*labSq h D B z α r t 1 =
      2*factorIn p*(commonY a p t r)^2 := by
  simp [lab_formula,s]
  ring

theorem asymmetry (t : ℝ) :
    labSq h D B z α r t 0 - labSq h D B z α r t 2 =
      4*factorIn p*commonY a p t r*B := by
  simp [lab_formula,s]
  ring

end Kasumi.Interaction
#print axioms Kasumi.Interaction.in_pos
#print axioms Kasumi.Interaction.out_pos
#print axioms Kasumi.Interaction.speed_sq
#print axioms Kasumi.Interaction.lab_formula
#print axioms Kasumi.Interaction.post_formula
#print axioms Kasumi.Interaction.drift_formula
#print axioms Kasumi.Interaction.amplitude
#print axioms Kasumi.Interaction.curvature
#print axioms Kasumi.Interaction.asymmetry
