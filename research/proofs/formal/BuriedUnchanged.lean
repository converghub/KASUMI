import BuriedCancellation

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

def reads (ψ : Gauge) (i : I) (F G P : ℝ → ℝ) :=
  ∀ q : I → State V, (∀ l, (q l).v 2 = 0) → ψ q = sensor i F G P q

theorem convert_cell (t : ℝ) (ψ : Gauge) (hs : reads ψ i F G P) :
    cell h D b y α t ψ = cell h D b y α t (sensor i F G P) := by
  have he (w : Field) (x : ℝ) :
      ψ (value D b y w t x) = sensor i F G P (value D b y w t x) :=
    hs _ fun _ => rfl
  simp only [cell,innerHalf,edgeHalf,sectionOf,he]

variable {q : ℝ} (k : Admits a q)
include hf
theorem independent (t : ℝ) (ψ : Gauge) (hs : reads ψ i F G P)
    (hp : ∀ x, P x = curvature G D*x+P 0) :
    cell h D b y α t ψ = cell k D b y α t ψ := by
  rw [convert_cell h D b y α i F G P t ψ hs,convert_cell k D b y α i F G P t ψ hs,
    observe h D b y α i F G P hf,observe k D b y α i F G P hf,
    linear_pressure h i P t hp,linear_pressure k i P t hp]
  ring

theorem transverse_statistics (t : ℝ) :
    cell h D b y α t (fun Q => F ((Q i).v 1)*(Q i).ρ) =
    cell k D b y α t (fun Q => F ((Q i).v 1)*(Q i).ρ) := by
  exact independent h D b y α i F (fun _ => 0) (fun _ => 0) hf k t _
    (by intro Q _; simp [sensor]) (by intro z; simp [curvature])

omit hf
theorem mass_equal (t : ℝ) :
    cell h D b y α t (fun Q => (Q i).ρ) = cell k D b y α t (fun Q => (Q i).ρ) := by
  simpa using transverse_statistics h D b y α i (fun _ => 1) continuous_const k t

theorem momentum_equal (t : ℝ) (z : V) :
    cell h D b y α t (fun Q => (Q i).ρ*(Q i).v z) =
    cell k D b y α t (fun Q => (Q i).ρ*(Q i).v z) := by
  fin_cases z
  · exact independent h D b y α i (fun _ => 0) id (fun _ => 0) continuous_const k t _
      (by intro Q _; simp [sensor,mul_comm]) (by intro x; simp only [curvature,id_eq]; ring)
  · simpa only [id_eq,mul_comm] using transverse_statistics h D b y α i id continuous_id k t
  exact independent h D b y α i (fun _ => 0) (fun _ => 0) (fun _ => 0) continuous_const k t _
    (by intro Q hz; simp [sensor,hz]) (by intro x; simp [curvature])

theorem energy_equal (t : ℝ) :
    cell h D b y α t (fun Q => FrontHeat.E (g L hL i) (Q i)) =
    cell k D b y α t (fun Q => FrontHeat.E (g L hL i) (Q i)) := by
  refine independent h D b y α i (fun x => x^2/2) (fun x => x^2/2) (fun x => x+L i)
    (by fun_prop) k t _ ?_ ?_
  · intro Q hz
    norm_num [FrontHeat.E,FrontHeat.U,g,Fin.sum_univ_three,hz,sensor]
    ring
  intro z
  unfold curvature
  ring

end Kasumi.Buried
#print axioms Kasumi.Buried.convert_cell
#print axioms Kasumi.Buried.independent
#print axioms Kasumi.Buried.transverse_statistics
#print axioms Kasumi.Buried.mass_equal
#print axioms Kasumi.Buried.momentum_equal
#print axioms Kasumi.Buried.energy_equal
