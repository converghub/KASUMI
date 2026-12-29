import CoupledElastic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Space-time equations. Slot zero is time. Every divergence acts on
actual functions. No equation for thermal energy is supplied by the caller. -/
noncomputable section
namespace Kasumi.Coupled
open Finset
abbrev Slot := Fin 4
abbrev X := Slot → ℝ
abbrev Scalar := X → ℝ
abbrev Current := Slot → Scalar

def basis (k : Slot) : X := Pi.single k 1
def ray (k : Slot) (z : X) (s : ℝ) : X := z + s • basis k
def dx (k : Slot) (f : Scalar) (z : X) := fderiv ℝ f z (basis k)
def divergence (C : Current) (z : X) := ∑ k, dx k (C k) z

theorem ray_zero (k : Slot) (z : X) : ray k z 0 = z := by simp [ray]

theorem along {f : Scalar} {z : X} (h : DifferentiableAt ℝ f z) (k : Slot) :
    HasDerivAt (fun s => f (ray k z s)) (dx k f z) 0 :=
  h.hasFDerivAt.hasLineDerivAt (basis k)

theorem dx_sum {I : Type*} [Fintype I] (f : I → Scalar) {z : X}
    (h : ∀ i, DifferentiableAt ℝ (f i) z) (k : Slot) :
    dx k (fun x => ∑ i, f i x) z = ∑ i, dx k (f i) z := by
  have d := HasFDerivAt.sum (u := univ) (fun i _ => (h i).hasFDerivAt)
  unfold dx
  rw [d.fderiv,ContinuousLinearMap.sum_apply]

def trace (G : Mat) := ∑ i, G i i
def sym (G : Mat) : Mat := fun i j => (G i j + G j i)/2
def diss (μ ζ : ℝ) (G : Mat) :=
  2 * μ * (∑ i, ∑ j, (sym G i j)^2) + ζ * (trace G)^2

theorem symmetric_power (G : Mat) :
    contract (sym G) G = ∑ i, ∑ j, (sym G i j)^2 := by
  have e : contract (sym G) G = ∑ i, ∑ j, sym G i j * G j i := by
    unfold contract
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp [sym,add_comm]
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [two_mul]
  conv_lhs => rhs; rw [e]
  simp only [contract, ←sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold sym
  ring

theorem spin_free (μ ζ : ℝ) (G : Mat) (h : ∀ i j, G i j = -G j i) :
    diss μ ζ G = 0 := by
  have a : ∀ i j, sym G i j = 0 := fun i j => by unfold sym; linarith only [h i j]
  have b : ∀ i, G i i = 0 := fun i => by linarith only [h i i]
  simp [diss,trace,a,b]

structure Body where
  ρ : Scalar
  e : Scalar
  p : Scalar
  θ : Scalar
  v : X → Vec
  F : X → Mat
  q : X → Vec
  W : Mat → ℝ
  P : Mat → Mat
  μ : Scalar
  ζ : Scalar
  solid : Bool

def grad (b : Body) (z : X) : Mat := fun i j => dx j.succ (fun x => b.v x i) z
def stress (b : Body) (z : X) : Mat := fun i j =>
  (if i = j then -b.p z + b.ζ z * trace (grad b z) else 0) +
  b.ρ z * elastic (b.P (b.F z)) (b.F z) i j + 2 * b.μ z * sym (grad b z) i j
def reversible (b : Body) (z : X) := -b.p z * trace (grad b z)
def viscosity (b : Body) (z : X) := diss (b.μ z) (b.ζ z) (grad b z)

theorem stress_power (b : Body) (z : X) :
    contract (stress b z) (grad b z) = reversible b z + viscosity b z +
      b.ρ z * contract (b.P (b.F z)) (stretch (grad b z) (b.F z)) := by
  rw [elastic_power]
  unfold viscosity diss
  rw [←symmetric_power]
  unfold contract stress reversible
  simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true,
    mul_assoc,←mul_sum]
  unfold trace
  ring

def mass (b : Body) : Current := fun k x => b.ρ x * Fin.cases 1 (b.v x) k
def traction (b : Body) (i : Axis) : Current := fun k x => Fin.cases 0 (stress b x i) k
def momentum (b : Body) (i : Axis) : Current :=
  fun k x => mass b k x * b.v x i - traction b i k x
def thermal (b : Body) : Current :=
  fun k x => mass b k x * b.e x + Fin.cases 0 (b.q x) k
def kinetic (b : Body) (x : X) := (∑ i, (b.v x i)^2)/2
def total (b : Body) : Current := fun k x =>
  thermal b k x + mass b k x * (b.W (b.F x) - kinetic b x) +
    ∑ i, momentum b i k x * b.v x i

theorem total_formula (b : Body) (k : Slot) (x : X) :
    total b k x = thermal b k x + mass b k x * (b.W (b.F x) + kinetic b x) -
      ∑ i, traction b i k x * b.v x i := by
  simp only [total,momentum,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum,kinetic,pow_two]
  ring

structure Regular (b : Body) (z : X) : Prop where
  potential : Potential b.W b.P
  velocity : ∀ i, DifferentiableAt ℝ (fun x => b.v x i) z
  deform : ∀ i a, DifferentiableAt ℝ (fun x => b.F x i a) z
  m : ∀ k, DifferentiableAt ℝ (mass b k) z
  p : ∀ i k, DifferentiableAt ℝ (momentum b i k) z
  u : ∀ k, DifferentiableAt ℝ (thermal b k) z
  e : ∀ k, DifferentiableAt ℝ (total b k) z

def dF (b : Body) (k : Slot) (z : X) : Mat := fun i a => dx k (fun x => b.F x i a) z
def dv (b : Body) (k : Slot) (z : X) : Vec := fun i => dx k (fun x => b.v x i) z
def advect (b : Body) (z : X) : Mat := fun i a => ∑ k, mass b k z * dF b k z i a

variable {b : Body} {z : X}
theorem kinetic_rate (h : Regular b z) (k : Slot) :
    HasDerivAt (fun s => kinetic b (ray k z s)) (∑ i, b.v z i * dv b k z i) 0 := by
  apply ((HasDerivAt.sum (u := univ) fun i _ => (along (h.velocity i) k).pow 2).div_const
    (2 : ℝ)).congr_deriv
  simp only [sum_div,ray_zero,dv]
  exact sum_congr rfl fun i _ => by norm_num; ring

theorem total_rate (h : Regular b z) (k : Slot) :
    dx k (total b k) z = dx k (thermal b k) z +
      dx k (mass b k) z * (b.W (b.F z) - kinetic b z) +
      mass b k z * contract (b.P (b.F z)) (dF b k z) +
      (∑ i, dx k (momentum b i k) z * b.v z i) -
      ∑ i, traction b i k z * dv b k z i := by
  have w := h.potential (fun s => b.F (ray k z s)) 0 (dF b k z)
    (fun i a => along (h.deform i a) k)
  have p := HasDerivAt.sum (u := univ) fun i _ =>
    (along (h.p i k) k).mul (along (h.velocity i) k)
  have t := ((along (h.u k) k).add ((along (h.m k) k).mul
    (w.sub (kinetic_rate h k)))).add p
  rw [(along (h.e k) k).unique t]
  simp only [ray_zero,sum_add_distrib]
  have a : (∑ i, momentum b i k z * dx k (fun x => b.v x i) z) =
      mass b k z * (∑ i, b.v z i * dv b k z i) - ∑ i, traction b i k z * dv b k z i := by
    simp only [momentum,dv,sub_mul,sum_sub_distrib,mul_assoc,←mul_sum]
  rw [a]
  ring

theorem advect_power (b : Body) (z : X) (P : Mat) :
    (∑ k, mass b k z * contract P (dF b k z)) = contract P (advect b z) := by
  simp only [contract,advect,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun k _ => ?_
  ring

theorem power (b : Body) (z : X) :
    (∑ k, ∑ i, traction b i k z * dv b k z i) = contract (stress b z) (grad b z) := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ]
  simp [traction,dv,grad]

theorem transport (h : Regular b z) :
    divergence (total b) z = divergence (thermal b) z +
      divergence (mass b) z * (b.W (b.F z) - kinetic b z) +
      contract (b.P (b.F z)) (advect b z) +
      (∑ i, divergence (momentum b i) z * b.v z i) -
      contract (stress b z) (grad b z) := by
  unfold divergence
  simp only [total_rate h,sum_sub_distrib,sum_add_distrib,advect_power,power]
  rw [sum_comm (f := fun k i => dx k (momentum b i k) z * b.v z i)]
  simp only [sum_mul]

/-- Conservative residuals use positive resistance. The last contraction
measures violations of the transport law for F, including shear components. -/
def defect (b : Body) (z : X) (f : Vec) (s : ℝ) :=
  divergence (total b) z - s -
    (∑ i, (divergence (momentum b i) z + f i) * b.v z i) +
    (kinetic b z - b.W (b.F z)) * divergence (mass b) z -
    contract (b.P (b.F z)) (fun i a => advect b z i a -
      b.ρ z * stretch (grad b z) (b.F z) i a)

theorem residual (h : Regular b z) (f : Vec) (s : ℝ) :
    divergence (thermal b) z = reversible b z + viscosity b z + s +
      (∑ i, f i * b.v z i) + defect b z f s := by
  unfold defect
  rw [transport h,stress_power]
  have c (P A B : Mat) (r : ℝ) :
      contract P (fun i a => A i a - r * B i a) = contract P A - r * contract P B := by
    simp only [contract,mul_sub,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
    ring
  rw [c]
  simp only [add_mul,sum_add_distrib]
  ring

structure Equations (b : Body) (z : X) (f : Vec) (s : ℝ) : Prop extends Regular b z where
  density : 0 < b.ρ z
  shear : 0 ≤ b.μ z
  volume : 0 ≤ b.ζ z
  continuity : divergence (mass b) z = 0
  impulse : ∀ i, divergence (momentum b i) z = -f i
  energy : divergence (total b) z = s
  kinematics : ∀ i a, advect b z i a = b.ρ z * stretch (grad b z) (b.F z) i a

theorem exact_rate {f : Vec} {s : ℝ} (h : Equations b z f s) :
    divergence (thermal b) z = reversible b z + viscosity b z + s +
      (∑ i, f i * b.v z i) ∧ 0 ≤ viscosity b z := by
  have a : defect b z f s = 0 := by
    simp [defect,h.continuity,h.impulse,h.energy,h.kinematics,contract]
  rw [residual h.toRegular f s,a,add_zero]
  exact ⟨rfl, add_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.shear)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg h.volume (sq_nonneg _))⟩

variable {I : Type*} [Fintype I]
structure Mixture (I : Type*) where
  phase : I → Body
  resistance : X → I → I → ℝ
  exchange : X → I → I → ℝ

def velocities (m : Mixture I) (z : X) := fun i => (m.phase i).v z
def resistance (m : Mixture I) (z : X) := PhaseDrag.force (velocities m z) (m.resistance z)
def energySource (m : Mixture I) (z : X) (i : I) :=
  -PhaseDrag.lap (m.resistance z) (PhaseDrag.sq (velocities m z)) i / 2 -
    PhaseDrag.lap (m.exchange z) (fun j => (m.phase j).θ z) i
def current (m : Mixture I) : Current := fun k x => ∑ i, thermal (m.phase i) k x
def compression (m : Mixture I) (z : X) := ∑ i, reversible (m.phase i) z
def drag (m : Mixture I) (z : X) :=
  ∑ i, PhaseDrag.heat (velocities m z) (m.resistance z) i
def loss (m : Mixture I) (solid : Bool) (z : X) :=
  ∑ i, if (m.phase i).solid = solid then viscosity (m.phase i) z else 0

structure System (m : Mixture I) (z : X) : Prop where
  pairs : PhaseDrag.Law (m.resistance z)
  exchange : PhaseDrag.Law (m.exchange z)
  eqs : ∀ i, Equations (m.phase i) z (resistance m z i) (energySource m z i)

variable {m : Mixture I}
theorem cancellation (h : System m z) :
    (∀ a, (∑ i, divergence (momentum (m.phase i) a) z) = 0) ∧
    (∑ i, divergence (total (m.phase i)) z) = 0 := by
  constructor
  · intro a
    simp only [fun i => (h.eqs i).impulse a,resistance,PhaseDrag.force,
      sum_neg_distrib,PhaseDrag.balanced_force h.pairs.1, neg_zero]
  · simp only [fun i => (h.eqs i).energy,energySource,sum_sub_distrib,←sum_div,
      sum_neg_distrib,PhaseDrag.balanced_force h.pairs.1,
      PhaseDrag.balanced_force h.exchange.1,neg_zero,zero_div,sub_zero]

theorem current_diff (h : System m z) (k : Slot) : DifferentiableAt ℝ (current m k) z :=
  DifferentiableAt.sum fun i _ => (h.eqs i).u k

theorem mixture_rate (h : System m z) :
    divergence (current m) z = compression m z + drag m z + loss m false z + loss m true z ∧
    0 ≤ drag m z ∧ 0 ≤ loss m false z ∧ 0 ≤ loss m true z := by
  have nonneg (a : Bool) : 0 ≤ loss m a z :=
    sum_nonneg fun i _ => ite_nonneg (exact_rate (h.eqs i)).2 le_rfl
  refine ⟨?_,sum_nonneg (fun i _ => PhaseDrag.nonnegative _ h.pairs i),nonneg _,nonneg _⟩
  have eq (i : I) : divergence (thermal (m.phase i)) z =
      reversible (m.phase i) z + PhaseDrag.heat (velocities m z) (m.resistance z) i +
      (if (m.phase i).solid = false then viscosity (m.phase i) z else 0) +
      (if (m.phase i).solid = true then viscosity (m.phase i) z else 0) -
      PhaseDrag.lap (m.exchange z) (fun j => (m.phase j).θ z) i := by
    rw [(exact_rate (h.eqs i)).1, PhaseDrag.local_power]
    unfold PhaseAffine.dot energySource resistance velocities
    simp only [mul_comm (PhaseDrag.force _ _ _ _)]
    cases (m.phase i).solid <;> simp <;> ring
  have d (k : Slot) :
      dx k (current m k) z = ∑ i, dx k (thermal (m.phase i) k) z :=
    dx_sum _ (fun i => (h.eqs i).u k) _
  simp only [divergence,d]
  rw [sum_comm]
  change (∑ i, divergence (thermal (m.phase i)) z) = _
  simp only [eq,sum_sub_distrib,sum_add_distrib,PhaseDrag.balanced_force h.exchange.1,
    sub_zero,compression,drag,loss]

end Kasumi.Coupled
#print axioms Kasumi.Coupled.ray_zero
#print axioms Kasumi.Coupled.along
#print axioms Kasumi.Coupled.dx_sum
#print axioms Kasumi.Coupled.symmetric_power
#print axioms Kasumi.Coupled.spin_free
#print axioms Kasumi.Coupled.stress_power
#print axioms Kasumi.Coupled.total_formula
#print axioms Kasumi.Coupled.kinetic_rate
#print axioms Kasumi.Coupled.total_rate
#print axioms Kasumi.Coupled.advect_power
#print axioms Kasumi.Coupled.power
#print axioms Kasumi.Coupled.transport
#print axioms Kasumi.Coupled.residual
#print axioms Kasumi.Coupled.exact_rate
#print axioms Kasumi.Coupled.cancellation
#print axioms Kasumi.Coupled.current_diff
#print axioms Kasumi.Coupled.mixture_rate
