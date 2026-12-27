import OpenFV
import Slab

/-! Fix one spatial operator, one mesh, one initial projection and one
sequence of times. The two discrete trajectories may have different states
and therefore different fluxes, even at the same step. -/
noncomputable section
namespace Kasumi.CompareFV
open Finset MeasureTheory Set FaceHeat
open StiffPhase (EOS)
variable {C F I A : Type*} [Fintype C] [Fintype F] [Fintype I] [Fintype A]

structure Scheme (C F I A : Type*) where
  V : C → ℝ
  pos : ∀ c, 0 < V c
  faces : ℝ → State C I A → Flux C F I A
  ports : ℝ → State C I A → OpenFV.Input C I A

structure Physical (g : I → EOS) (V : C → ℝ) (v : State C I A) : Prop where
  mass : ∀ c i, 0 < v.m c i
  temp : ∀ c i, 0 < v.T c i
  eos : ∀ c i, v.E c i = v.m c i*((g i).cv*v.T c i+(g i).q+PhaseDrag.sq (v.u c) i/2)
    + V c*(g i).pInf

variable (g : I → EOS) (S : Scheme C F I A)
    (q : ℝ → State C I A) (t : ℕ → ℝ) (v : ℕ → State C I A)

def power (x : ℝ) (y : State C I A) := OpenFV.source y (S.faces x y) (S.ports x y)
def dt (i : ℕ) := t (i+1)-t i

def eval (i : ℕ) := S.faces (t (i+1)) (v (i+1))
def port (i : ℕ) := S.ports (t (i+1)) (v (i+1))

def quadrature (N : ℕ) :=
  ∑ i ∈ range N, dt t i * power S (t (i+1)) (v (i+1))
def loss (v : ℕ → State C I A) (N : ℕ) :=
  ∑ i ∈ range N, FaceTime.timeLoss (v i) (v (i+1))
def defect (N : ℕ) :=
  ∑ i ∈ range N, OpenFV.residualWork (v i) (v (i+1)) (eval S t v i) (port S t v i) (dt t i)

def semivalue (a b : ℝ) := ∫ s in a..b, power S s (q s)
def increment (N : ℕ) := internal (v N) - internal (v 0)

structure Semi (a b : ℝ) : Prop where
  physical : ∀ x ∈ Icc a b, Physical g S.V (q x)
  ode : ∀ x ∈ Icc a b, OpenFV.At q (S.faces x (q x)) (S.ports x (q x)) x
  finite : IntervalIntegrable (fun x => power S x (q x)) volume a b

structure Path (N : ℕ) : Prop where
  physical : ∀ i, i ≤ N → Physical g S.V (v i)
  diffusion : ∀ i < N, ∀ e j, 0 ≤ (eval S t v i).diff e j
  drag : ∀ i < N, ∀ c, PhaseDrag.Law ((eval S t v i).k c)
  exchange : ∀ i < N, ∀ c, PhaseDrag.Law ((eval S t v i).h c)

def Exact (N : ℕ) := ∀ i < N, OpenFV.Exact (v i) (v (i+1)) (eval S t v i) (port S t v i) (dt t i)

structure Trial (z : ℕ → State C I A) (N : ℕ) (a b : ℝ) : Prop where
  times : t 0 = a ∧ t N = b ∧ ∀ i < N, t i < t (i+1)
  initial : v 0 = q a ∧ z 0 = q a
  semi : Semi g S q a b
  converged : Path g S t v N
  complete : Exact S t v N
  stopped : Path g S t z N

variable {g S q t v} {N : ℕ} {a b : ℝ}

theorem continuous_time (ht : a ≤ b) (h : Semi g S q a b) :
    semivalue S q a b = internal (q b) - internal (q a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => internal (q x))
    ?_ h.finite
  rw [uIcc_of_le ht]
  exact fun x hx => OpenFV.rate (h.ode x hx)

theorem sum_path (h : Path g S t v N) :
    increment v N = quadrature S t v N + loss v N + defect S t v N := by
  rw [increment,←sum_range_sub (fun j => internal (v j)) N]
  simp only [quadrature,loss,defect,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  exact OpenFV.step (v i) (v (i+1)) (eval S t v i) (port S t v i) (dt t i)
    (fun c => (h.drag i (mem_range.mp hi) c).1) (fun c => (h.exchange i (mem_range.mp hi) c).1)

omit [Fintype F] in
theorem positive_loss (h : Path g S t v N) : 0 ≤ loss v N :=
  sum_nonneg fun i hi => FaceTime.nonnegative _ (h.physical i (mem_range.mp hi).le).mass

theorem no_defect (h : Exact S t v N) : defect S t v N = 0 :=
  sum_eq_zero fun i hi => OpenFV.vanishes (h i (mem_range.mp hi))

theorem integrated (h : Path g S t v N) (he : Exact S t v N) :
    increment v N = quadrature S t v N + loss v N := by
  rw [sum_path h,no_defect he,add_zero]

end Kasumi.CompareFV
#print axioms Kasumi.CompareFV.continuous_time
#print axioms Kasumi.CompareFV.sum_path
#print axioms Kasumi.CompareFV.positive_loss
#print axioms Kasumi.CompareFV.no_defect
#print axioms Kasumi.CompareFV.integrated
