import medium_mach
import sweep_heat

/-! A compressive front with a transported tangential velocity.
The profile may vary across labels and in the second transverse coordinate.
The four arguments of a field are laboratory time and Cartesian x, y, z. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Wave
open Reaction Material MeasureTheory Set
open NormalTrace (j u localState)

abbrev Gas := NormalTrace.State (Fin 3)
abbrev Field := ℝ → ℝ → ℝ → ℝ → Gas
abbrev Profile := ℝ × ℝ → ℝ

inductive Law
  | mass
  | momentum (i : Fin 3)
  | energy
  | entropy

def amount (k : Law) (a : Gas) : ℝ :=
  match k with
  | .mass => a.ρ
  | .momentum i => a.ρ*a.v i
  | .energy => FrontHeat.E pistonGas a
  | .entropy => a.ρ*StiffPhase.s pistonGas (localState normal a)

def pressureTerm (k : Law) (i : Fin 3) (a : Gas) : ℝ :=
  match k with
  | .momentum j => if j = i then FrontHeat.p pistonGas a else 0
  | .energy => FrontHeat.p pistonGas a * a.v i
  | _ => 0

def flux (k : Law) (i : Fin 3) (a : Gas) :=
  a.v i * amount k a + pressureTerm k i a

def movingFlux (k : Law) (D : ℝ) (a : Gas) :=
  flux k 0 a - D * amount k a

/-- A classical balance for each Cartesian current, with existence of
all four derivatives explicit. -/
def ClassicalBalance (w : Field) (k : Law) : Prop :=
  ∀ t x y z, ∃ a b c d : ℝ,
    HasDerivAt (fun s => amount k (w s x y z)) a t ∧
    HasDerivAt (fun s => flux k 0 (w t s y z)) b x ∧
    HasDerivAt (fun s => flux k 1 (w t x s z)) c y ∧
    HasDerivAt (fun s => flux k 2 (w t x y s)) d z ∧
    a+b+c+d = 0

def swirl (a : Gas) (b : ℝ) : Gas := {a with v := ![a.v 0,b,0]}

def phase (D m ρ t x : ℝ) := ρ*(x-D*t)-m*t

def flow (D m : ℝ) (a : Gas) (F : Profile) : Field :=
  fun t x _ z => swirl a (F (phase D m a.ρ t x,z))

def vorticityZ (w : Field) (t x y z : ℝ) :=
  deriv (fun s => (w t s y z).v 1) x - deriv (fun s => (w t x s z).v 0) y

variable (a : Gas) (k : Law) {F : Profile}

theorem stress_x (b : ℝ) : pressureTerm k 0 (swirl a b) = pressureTerm k 0 a := by
  cases k <;> rfl

theorem flux_z (b : ℝ) : flux k 2 (swirl a b) = pressureTerm k 2 (swirl a 0) := by
  unfold flux
  rw [show (swirl a b).v 2 = 0 from rfl, zero_mul,zero_add]
  cases k <;> rfl

theorem value_smooth : ContDiff ℝ 1 (fun b => amount k (swirl a b)) := by
  cases k with
  | mass => exact contDiff_const
  | momentum i =>
    fin_cases i <;> simp [amount,swirl]
    · exact contDiff_const
    · exact contDiff_const.mul contDiff_id
    · exact contDiff_const
  | energy =>
    simp only [amount,FrontHeat.E,FrontHeat.U,swirl,Fin.sum_univ_three]
    simp
    exact contDiff_const.add ((contDiff_const.mul
      (contDiff_const.add (contDiff_id.pow 2))).div_const 2)
  | entropy =>
    exact contDiff_const (c:=a.ρ * StiffPhase.s pistonGas (localState normal a))

def profileAmount (F : Profile) (z ξ : ℝ) := amount k (swirl a (F (ξ,z)))

theorem profile_smooth (hF : ContDiff ℝ 1 F) (z : ℝ) :
    ContDiff ℝ 1 (profileAmount a k F z) :=
  (value_smooth a k).comp (hF.comp (contDiff_id.prodMk contDiff_const))

theorem normal_flux (a : Gas) : u normal a = a.v 0 := by
  simp [u,normal,Fin.sum_univ_three]

variable {D m : ℝ}

theorem phase_rate (hm : j normal D a = m) (t x : ℝ) :
    HasDerivAt (fun s => phase D m a.ρ s x) (-(a.ρ*a.v 0)) t ∧
    HasDerivAt (fun s => phase D m a.ρ t s) a.ρ x := by
  rw [j,normal_flux] at hm
  constructor
  · have h := ((((hasDerivAt_id' t).const_mul D).const_sub x).const_mul a.ρ).sub
      ((hasDerivAt_id' t).const_mul m)
    exact h.congr_deriv (by linarith only [hm])
  · have h := (((hasDerivAt_id' x).sub_const (D*t)).const_mul a.ρ).sub_const (m*t)
    exact h.congr_deriv (by ring)

theorem classical (hm : j normal D a = m) (hF : ContDiff ℝ 1 F) :
    ClassicalBalance (flow D m a F) k := by
  intro t x y z
  have h := ((profile_smooth a k hF z).differentiable (by norm_num)
    (phase D m a.ρ t x)).hasDerivAt
  obtain ⟨ht,hx⟩ := phase_rate a hm t x
  have he : (fun s => flux k 0 (flow D m a F t s y z)) =
      fun s => a.v 0 * profileAmount a k F z (phase D m a.ρ t s) + pressureTerm k 0 a := by
    funext s
    rw [flux,flow,stress_x]
    rfl
  have hz : (fun s => flux k 2 (flow D m a F t x y s)) =
      fun _ => pressureTerm k 2 (swirl a 0) := funext fun _ => flux_z a k _
  rw [he,hz]
  have ht' := h.comp t ht
  have hx' := ((h.comp x hx).const_mul (a.v 0)).add_const (pressureTerm k 0 a)
  have hy' := hasDerivAt_const y (flux k 1 (flow D m a F t x y z))
  refine ⟨_,_,_,_,ht',hx',hy',hasDerivAt_const z _,?_⟩
  ring

theorem curl_formula (D m : ℝ) (hF : ContDiff ℝ 1 F) (t x y z : ℝ) :
    vorticityZ (flow D m a F) t x y z =
      a.ρ * deriv (fun ξ => F (ξ,z)) (phase D m a.ρ t x) := by
  have h : ContDiff ℝ 1 (fun ξ => F (ξ,z)) :=
    hF.comp (contDiff_id.prodMk contDiff_const)
  have hf := (h.differentiable (by norm_num) (phase D m a.ρ t x)).hasDerivAt
  have hx : HasDerivAt (fun s => phase D m a.ρ t s) a.ρ x :=
    ((((hasDerivAt_id' x).sub_const (D*t)).const_mul a.ρ).sub_const (m*t)).congr_deriv
      (by ring)
  change deriv (fun s => F (phase D m a.ρ t s,z)) x - deriv (fun _ => a.v 0) y = _
  rw [show deriv (fun s => F (phase D m a.ρ t s,z)) x = _ from (hf.comp x hx).deriv,
    deriv_const,sub_zero,mul_comm]

end Kasumi.FreeBoundary.Medium.Wave
end
#print axioms Kasumi.FreeBoundary.Medium.Wave.stress_x
#print axioms Kasumi.FreeBoundary.Medium.Wave.flux_z
#print axioms Kasumi.FreeBoundary.Medium.Wave.value_smooth
#print axioms Kasumi.FreeBoundary.Medium.Wave.profile_smooth
#print axioms Kasumi.FreeBoundary.Medium.Wave.normal_flux
#print axioms Kasumi.FreeBoundary.Medium.Wave.phase_rate
#print axioms Kasumi.FreeBoundary.Medium.Wave.classical
#print axioms Kasumi.FreeBoundary.Medium.Wave.curl_formula
