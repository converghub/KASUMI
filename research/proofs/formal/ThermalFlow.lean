import ThermalData
import ContinuumVortex

/-! A finite number of interacting Euler constituents on the same space-time
domain. For the chosen initial temperature profile and matching drag and
exchange coefficients, each total energy stays fixed during dissipation. -/
noncomputable section
namespace Kasumi.Thermal
open Finset PhaseAffine PhaseDrag EulerRay
open Continuum (D X axis coord Slot keep keep_rate keep_pos last3)
open NormalTrace (State)
open StiffPhase (EOS)
attribute [local simp] last3
variable {P : Type*}

abbrev Fluid (P : Type*) := ℝ → X → P → State D
def trace (u : Fluid P) (t : ℝ) (x : X) : Slot → ℝ → P → State D
  | none => fun s => u s x
  | some b => fun s => u t (Function.update x b s)

theorem base (u : Fluid P) (t : ℝ) (x : X) (b : Slot) :
    trace u t x b (coord t x b) = u t x := by
  cases b <;> simp [trace,coord]

def speed (e : EOS) := Real.sqrt (e.γ*((e.γ-1)*2))

def baseFlow (b : ℝ) (x : X) := b + Real.sin (x 2)

def parcel (e : EOS) (B z : ℝ) : State D :=
  ⟨1,(e.γ-1)*keep (2-z^2/2),![B,z,0],one_pos,
   mul_pos (sub_pos.mpr e.exponent) (keep_pos _)⟩

def flow (g : P → EOS) (b : ℝ) (z : ℝ → P → ℝ) : Fluid P :=
  fun t x i => parcel (g i) (baseFlow b x) (z t i)

theorem positive {z : ℝ} (h : z^2 ≤ 1) : 0 < 2-z^2/2 := by linarith

theorem energy (e : EOS) (B z : ℝ) :
    FrontHeat.E e (parcel e B z) = keep (2-z^2/2) + e.pInf + e.q + (B^2+z^2)/2 := by
  simp [FrontHeat.E,FrontHeat.U,parcel,Fin.sum_univ_three,
    mul_div_cancel_left₀ _ (sub_pos.mpr e.exponent).ne']

theorem stationary (e : EOS) (B : ℝ) {z : ℝ} (h : z^2 ≤ 1) :
    FrontHeat.E e (parcel e B z) = 2 + e.pInf + e.q + B^2/2 := by
  rw [energy,keep,if_pos (positive h)]
  ring

def machNo (e : EOS) (q : State D) := Real.sqrt ((∑ a, q.v a^2)*q.ρ/(e.γ*q.p))

theorem mach (g : P → EOS) {M : ℝ} (hM : 0 ≤ M) (z : ℝ → P → ℝ) (i : P)
    (t : ℝ) (hz : z t i = 0) :
    machNo (g i) (flow g (M*speed (g i)) z t 0 i) = M := by
  have hp : 0 < (g i).γ * (((g i).γ-1)*2) :=
    mul_pos (zero_lt_one.trans (g i).exponent) (mul_pos (sub_pos.mpr (g i).exponent) (by norm_num))
  have hs : speed (g i)^2 = (g i).γ * (((g i).γ-1)*2) := Real.sq_sqrt hp.le
  norm_num [machNo,flow,parcel,baseFlow,hz,keep,Fin.sum_univ_three]
  rw [mul_pow,hs,mul_div_cancel_right₀ _ hp.ne',Real.sqrt_sq hM]

def spin (u : Fluid P) (t : ℝ) (x : X) (i : P) :=
  deriv (fun a => (u t (Function.update x 2 a) i).v 0) (x 2) -
  deriv (fun a => (u t (Function.update x 0 a) i).v 2) (x 0)

theorem vorticity (g : P → EOS) (b : ℝ) (z : ℝ → P → ℝ) (t : ℝ) (x : X) (i : P) :
    spin (flow g b z) t x i = Real.cos (x 2) := by
  simp [spin,flow,parcel,baseFlow]

def timeRate (v : ℝ) : Rates D := ⟨0,![0,v,0],0,![0,v,0]⟩
def spaceRate (x : X) (a : D) : Rates D :=
  ⟨0,0,0,![if a=2 then Real.cos (x 2) else 0,0,0]⟩

theorem clock (e : EOS) (B : ℝ) {w : ℝ → ℝ} {v t : ℝ} (h : HasDerivAt w v t)
    (hp : w t ^ 2 ≤ 1) :
    Along e (axis none) (fun s => parcel e B (w s)) t (timeRate v) := by
  have hu (s : ℝ) : NormalTrace.u (time D).ν (parcel e B (w s)) = 0 := by
    simp [NormalTrace.u,time]
  have hd := keep_rate (((h.pow 2).div_const 2).const_sub (2 : ℝ)) (positive hp)
  constructor <;> simp only [axis,mass,mom,total,NormalTrace.j,hu,energy,timeRate]
  · simpa [time,parcel] using hasDerivAt_const t (1:ℝ)
  · intro a
    fin_cases a <;> simp [time,parcel] <;> first | exact h | exact hasDerivAt_const _ _
  · have he := ((hd.add_const e.pInf).add_const e.q).add
      (((h.pow 2).const_add (B^2)).div_const 2)
    simpa [time] using he
  · intro a
    fin_cases a <;> simp [parcel] <;> first | exact h | exact hasDerivAt_const _ _

theorem spatial (e : EOS) (b z : ℝ) (x : X) (a : D) :
    Along e (axis (some a)) (fun s => parcel e (baseFlow b (Function.update x a s)) z)
      (x a) (spaceRate x a) := by
  have hu (s : ℝ) : NormalTrace.u (axis (some a)).ν
      (parcel e (baseFlow b (Function.update x a s)) z) =
      (parcel e (baseFlow b (Function.update x a s)) z).v a := by
    simp [NormalTrace.u,axis]
  constructor <;> simp only [mass,mom,total,NormalTrace.j,hu,spaceRate] <;>
    fin_cases a <;> simp [axis,parcel,FrontHeat.p,baseFlow] <;>
    intros <;> try exact hasDerivAt_const _ _
  all_goals rename_i c
  all_goals fin_cases c <;> simp <;>
    try exact hasDerivAt_const _ _
  exact Real.hasDerivAt_sin _

variable [Fintype P] {g : P → EOS} {k : P → P → ℝ} {z : ℝ → P → ℝ}

structure Shear (k : P → P → ℝ) (z : ℝ → P → ℝ) : Prop where
  bounded : ∀ t, 0 ≤ t → ∀ i, z t i ^ 2 ≤ 1
  evolution : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => z s i) (-lap k (z t) i) t

structure Local (g : P → EOS) (k : P → P → ℝ) (u : Fluid P) (t : ℝ) (x : X)
    (r : Slot → P → Rates D) : Prop where
  pde : At g axis (u t x) k k r
  lines : ∀ b i, Along (g i) (axis b) (fun s => trace u t x b s i) (coord t x b) (r b i)
  primitive : ∀ b i, DifferentiableAt ℝ (fun s => (trace u t x b s i).ρ) (coord t x b) ∧
    DifferentiableAt ℝ (fun s => (trace u t x b s i).p) (coord t x b)

def rates (k : P → P → ℝ) (w : P → ℝ) (x : X) : Slot → P → Rates D
  | none,i => timeRate (-lap k w i)
  | some a,_ => spaceRate x a

theorem force_eq (g : P → EOS) (b : ℝ) (z : ℝ → P → ℝ) (t : ℝ) (x : X)
    (k : P → P → ℝ) (i : P) :
    force (vel (flow g b z t x)) k i = ![0,lap k (z t) i,0] := by
  funext a
  fin_cases a <;> simp [force,vel,flow,parcel,lap]

theorem source (hc : ∀ i, (g i).cv = 1) (b : ℝ) (hs : Shear k z)
    {t : ℝ} (ht : 0 ≤ t) (x : X) (i : P) :
    let q := flow g b z t x
    heat (vel q) k i - lap k (temp g q) i - dot (q i).v (force (vel q) k i) = 0 := by
  let q := flow g b z t x
  have hT (j : P) : temp g q j = 2-z t j^2/2 := by
    simp only [temp,q,flow,parcel,keep,if_pos (positive (hs.bounded t ht j)),hc,mul_one,div_one,
      mul_div_cancel_left₀ _ (sub_pos.mpr (g j).exponent).ne']
  have hL : lap k (temp g q) i = -(lap k (sq (vel q)) i / 2) := by
    simp only [lap,hT,div_eq_mul_inv,sum_mul,←sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp [PhaseDrag.sq,vel,q,flow,parcel,Fin.sum_univ_three]
    ring
  dsimp only
  rw [local_power,hL]
  unfold vel
  ring

theorem classical (hc : ∀ i, (g i).cv = 1) (hk : Law k) (b : ℝ) (hs : Shear k z)
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    Local g k (flow g b z) t x (rates k (z t) x) := by
  constructor
  · refine ⟨hk,hk,?_,?_,?_⟩
    · intro i
      simp [Fintype.sum_option,rates,timeRate,spaceRate]
    · intro i a
      rw [Fintype.sum_option,force_eq]
      fin_cases a <;> simp [rates,timeRate,spaceRate]
    · intro i
      rw [Fintype.sum_option,source hc b hs ht x i]
      simp [rates,timeRate,spaceRate]
  · intro d i
    cases d with
    | none => exact clock _ _ (hs.evolution t ht i) (hs.bounded t ht i)
    | some a => exact spatial _ _ _ x a
  · intro d i
    cases d with
    | none =>
      have h := keep_rate ((((hs.evolution t ht i).pow 2).div_const 2).const_sub 2)
        (positive (hs.bounded t ht i))
      exact ⟨differentiableAt_const _,(h.const_mul _).differentiableAt⟩
    | some _ => exact ⟨differentiableAt_const _,differentiableAt_const _⟩

theorem entropy {u : Fluid P} {t : ℝ} {x : X} {r : Slot → P → Rates D}
    (h : Local g k u t x r) :
    (∀ i, ∑ a, deriv (fun s => ContinuumEntropy.current (g i) (axis a) (trace u t x a s i))
      (coord t x a) = ContinuumEntropy.production g (u t x) k k i) ∧
      0 ≤ ∑ i, ContinuumEntropy.production g (u t x) k k i :=
  ContinuumEntropy.balance h.pde (base _ _ _) h.lines h.primitive

end Kasumi.Thermal
#print axioms Kasumi.Thermal.base
#print axioms Kasumi.Thermal.positive
#print axioms Kasumi.Thermal.energy
#print axioms Kasumi.Thermal.stationary
#print axioms Kasumi.Thermal.mach
#print axioms Kasumi.Thermal.vorticity
#print axioms Kasumi.Thermal.clock
#print axioms Kasumi.Thermal.spatial
#print axioms Kasumi.Thermal.force_eq
#print axioms Kasumi.Thermal.source
#print axioms Kasumi.Thermal.classical
#print axioms Kasumi.Thermal.entropy
