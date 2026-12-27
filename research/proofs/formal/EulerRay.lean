import FrontHeat
import PhaseODE

/-! Conservative Euler fluxes resolved along a space-time covector
(-D,ν). The time slot uses (-D,ν)=(1,0). All product rules below act
on actual scalar functions on coordinate lines. -/
noncomputable section
namespace Kasumi.EulerRay
open Finset PhaseAffine PhaseDrag FrontHeat
open NormalTrace (State u j)
open StiffPhase (EOS)

variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]

structure Axis (A : Type*) where
  ν : A → ℝ
  D : ℝ

def time (A : Type*) : Axis A := ⟨0,-1⟩

def vel (q : I → State A) (i : I) := (q i).v
def temp (g : I → EOS) (q : I → State A) (i : I) :=
  (q i).p / (((g i).γ-1)*(q i).ρ) / (g i).cv

def kinetic (v : A → ℝ) := (∑ a, v a^2)/2
def mass (n : Axis A) (q : State A) := j n.ν n.D q
def mom (g : EOS) (n : Axis A) (q : State A) (a : A) :=
  mass n q*q.v a + p g q*n.ν a
def total (g : EOS) (n : Axis A) (q : State A) :=
  (u n.ν q-n.D)*E g q + p g q*u n.ν q
def inside (g : EOS) (n : Axis A) (q : State A) := flux g n.ν n.D q

structure Rates (A : Type*) where
  dm : ℝ
  dp : A → ℝ
  dE : ℝ
  dv : A → ℝ

structure Along (g : EOS) (n : Axis A) (q : ℝ → State A) (t : ℝ) (r : Rates A) : Prop where
  mass_eq : HasDerivAt (fun s => mass n (q s)) r.dm t
  mom_eq : ∀ a, HasDerivAt (fun s => mom g n (q s) a) (r.dp a) t
  energy_eq : HasDerivAt (fun s => total g n (q s)) r.dE t
  vel_eq : ∀ a, HasDerivAt (fun s => (q s).v a) (r.dv a) t

def value (g : EOS) (n : Axis A) (q : State A) (r : Rates A) :=
  r.dE - dot q.v r.dp + kinetic q.v*r.dm - p g q * dot n.ν r.dv

theorem representation (g : EOS) (n : Axis A) (q : State A) :
    total g n q - dot q.v (mom g n q) + kinetic q.v * mass n q = inside g n q := by
  have he : dot q.v (mom g n q) =
      mass n q * (∑ a, q.v a^2) + p g q * u n.ν q := by
    rw [dot,u,mul_sum,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    unfold mom
    ring
  rw [he,total,inside,flux,mass,NormalTrace.j,E,kinetic]
  ring

theorem differentiate {g : EOS} {n : Axis A} {q : ℝ → State A} {t : ℝ} {r : Rates A}
    (d : Along g n q t r) :
    HasDerivAt (fun s => inside g n (q s)) (value g n (q t) r) t := by
  have hK : HasDerivAt (fun s => kinetic (q s).v) (dot (q t).v r.dv) t := by
    have h := HasDerivAt.sum (u:=univ) fun a _ => (d.vel_eq a).pow 2
    convert h.div_const 2 using 1
    simp only [dot,div_eq_mul_inv,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    norm_num
    ring
  have hP := HasDerivAt.sum (u:=univ) fun a _ => (d.vel_eq a).mul (d.mom_eq a)
  have e := (d.energy_eq.sub hP).add (hK.mul d.mass_eq)
  have h1 : (∑ a, (r.dv a*mom g n (q t) a + (q t).v a*r.dp a)) =
      dot (q t).v r.dv * mass n (q t) + p g (q t)*dot n.ν r.dv + dot (q t).v r.dp := by
    simp only [dot,sum_mul,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    unfold mom
    ring
  convert e using 1
  · funext s
    exact (representation g n (q s)).symm
  · rw [h1,value]
    ring

structure At (g : I → EOS) (n : B → Axis A) (q : I → State A)
    (k h : I → I → ℝ) (r : B → I → Rates A) : Prop where
  drag : Law k
  exchange : Law h
  mass_eq : ∀ i, (∑ b, (r b i).dm) = 0
  mom_eq : ∀ i a, (∑ b, (r b i).dp a) = -force (vel q) k i a
  energy_eq : ∀ i, (∑ b, (r b i).dE) =
    heat (vel q) k i - lap h (temp g q) i - dot (q i).v (force (vel q) k i)

def compression (g : I → EOS) (n : B → Axis A) (q : I → State A) (r : B → I → Rates A) :=
  ∑ i, -(p (g i) (q i) * ∑ b, dot (n b).ν (r b i).dv)

def friction (q : I → State A) (k : I → I → ℝ) := ∑ i, heat (vel q) k i
def densityFlux (g : I → EOS) (n : Axis A) (q : I → State A) := ∑ i, inside (g i) n (q i)
def totalU (g : I → EOS) (q : I → State A) := ∑ i, U (g i) (q i)

theorem temporal (g : I → EOS) (q : I → State A) :
    densityFlux g (time A) q = totalU g q := by
  simp [densityFlux,inside,flux,time,NormalTrace.u,totalU]

variable {g : I → EOS} {n : B → Axis A} {q : I → State A}
  {k h : I → I → ℝ} {r : B → I → Rates A}

theorem local_balance (a : At g n q k h r) (i : I) :
    (∑ b, value (g i) (n b) (q i) (r b i)) =
      heat (vel q) k i - lap h (temp g q) i - p (g i) (q i)*(∑ b, dot (n b).ν (r b i).dv) := by
  have hp : (∑ b, dot (q i).v (r b i).dp) = -dot (q i).v (force (vel q) k i) := by
    unfold dot
    rw [sum_comm]
    simp only [←mul_sum,a.mom_eq,mul_neg,sum_neg_distrib]
  simp only [value,sum_sub_distrib,sum_add_distrib,←mul_sum,a.mass_eq,a.energy_eq,hp]
  ring

theorem mixture (a : At g n q k h r) :
    (∑ b, ∑ i, value (g i) (n b) (q i) (r b i)) =
      compression g n q r + friction q k := by
  rw [sum_comm]
  simp_rw [local_balance a]
  rw [compression,friction,sum_sub_distrib,sum_sub_distrib,balanced_force a.exchange.1,
    sum_neg_distrib]
  ring

theorem conservation (a : At g n q k h r) :
    (∀ d, (∑ i, ∑ b, (r b i).dp d) = 0) ∧ (∑ i, ∑ b, (r b i).dE) = 0 := by
  constructor
  · intro d
    simp only [a.mom_eq,force,sum_neg_distrib,balanced_force a.drag.1,neg_zero]
  simp only [a.energy_eq,sum_sub_distrib,balanced_force a.exchange.1,
    PhaseDrag.work (vel q) a.drag.1]
  simp [vel]

theorem positive (a : At g n q k h r) : 0 ≤ friction q k :=
  sum_nonneg fun i _ => nonnegative (vel q) a.drag i
end Kasumi.EulerRay
#print axioms Kasumi.EulerRay.representation
#print axioms Kasumi.EulerRay.differentiate
#print axioms Kasumi.EulerRay.temporal
#print axioms Kasumi.EulerRay.local_balance
#print axioms Kasumi.EulerRay.mixture
#print axioms Kasumi.EulerRay.conservation
#print axioms Kasumi.EulerRay.positive
