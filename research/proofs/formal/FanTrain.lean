import FanObservation

noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord
open intervalIntegral
open Buried (Gauge Train testSum measured transform)
open Buried (Matches)
variable {a : Range} {t : ℝ} {S T : Train a} {n N : ℕ}
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

variable (T : Train a) (t : ℝ) (ht : t ∈ Icc (0:ℝ) (window a))
def readShock := measured T (fun _ h => shock h D B z α L hL t)
def readDrag := measured T (fun _ h => drag h D B z α t)
def readWork := measured T (fun _ h => work h D B z α L hL t)
def gain := measured T (fun _ h =>
  internal h D B z α L hL t-internal h D B z α L hL 0)

theorem sum_affine (T : Train a) (f : ℝ → ℝ) (c d : ℝ) (hf : ∀ p, f p=c*p+d) :
    testSum T.points f = c*Buried.powers T.points 1+T.points.length*d := by
  rw [show f=(fun x => c*x+d) from funext hf,Buried.test_add,Buried.test_scale,Buried.test_constant]
  simp [Buried.powers,pow_one]

theorem pressure_gain (ht : 0 ≤ t) :
    gain D B z α L hL T t=
      4*t*Buried.powers T.points 1+T.points.length*(4*t*(3+∑ i,L i)) := by
  unfold gain
  rw [transform T _ (fun p => 4*t*(p+3)+4*t*(∑ i,L i)) (fun _ h => increment h D B z α L hL ht)]
  exact sum_affine _ _ _ _ (by intro; ring)

theorem friction_affine (a : Range) (p t : ℝ) :
    friction a p t=(friction a 1 t-friction a 0 t)*p+friction a 0 t := by
  unfold friction integrated excess
  ring

include ht
theorem shock_link :
    readShock D B z α L hL T t=Buried.readShock D (fun _ => z) 0 α L hL T t := by
  unfold readShock Buried.readShock
  congr 1
  funext p h
  rw [shock_total _ _ _ _ _ _ _ ht.1,Buried.shock_total h ht]
  ring

theorem drag_sum : readDrag D B z α T t =
    (friction a 1 t-friction a 0 t)*Buried.powers T.points 1+T.points.length*friction a 0 t := by
  unfold readDrag
  rw [transform T _ (fun p => friction a p t) (fun _ h => drag_total h ht D B z α)]
  exact sum_affine _ _ _ _ fun p => friction_affine a p t

theorem train_budget : gain D B z α L hL T t=readWork D B z α L hL T t+
    readShock D B z α L hL T t+readDrag D B z α T t := by
  let u := fun p => 4*t*((∑ i,L i)+p+3-rate p)-friction a p t
  let v := fun p => 4*t*rate p
  let w := fun p => friction a p t
  unfold gain readWork readShock readDrag
  rw [transform T _ u (fun _ h => rev_total h ht D B z α L hL),
    transform T _ v (fun _ h => shock_total h D B z α L hL ht.1),
    transform T _ w (fun _ h => drag_total h ht D B z α),
    transform T _ (fun p => u p+v p+w p),Buried.test_add,Buried.test_add]
  intro p h
  rw [exact_budget h ht,rev_total h ht,shock_total _ _ _ _ _ _ _ ht.1,drag_total h ht]

end Kasumi.Fan
#print axioms Kasumi.Fan.sum_affine
#print axioms Kasumi.Fan.pressure_gain
#print axioms Kasumi.Fan.friction_affine
#print axioms Kasumi.Fan.shock_link
#print axioms Kasumi.Fan.drag_sum
#print axioms Kasumi.Fan.train_budget
