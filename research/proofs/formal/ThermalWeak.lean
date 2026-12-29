import ThermalFlow
import ContinuumRegular

/-! Distributional conservation and entropy for any finite set of
constituents. The existing component currents are single-phase functions,
so we may evaluate them on constant tuples. The sources below always
evaluate the full interaction graph. -/
noncomputable section
namespace Kasumi.Thermal.Distribution
open EulerRay Finset MeasureTheory PhaseAffine
open Continuum (D X Slot coord Event direction4 Probe Component TestBalance integrate
  RegularAt RegularRate keep_rate last3)
open NormalTrace (State)
open StiffPhase (EOS)
attribute [local simp] last3

variable {P : Type*}

def current (e : EOS) (b : Slot) (q : State D) : Component → ℝ :=
  Continuum.current (fun _ => e) 0 b (fun _ => q)

def change (e : EOS) (b : Slot) (q : State D) (r : Rates D) : Component → ℝ :=
  Continuum.change (fun _ => e) 0 b (fun _ => q) r

theorem shifted (u : Fluid P) (y : Event) (b : Slot) (s : ℝ) (i : P) :
    let q := y + s • direction4 b
    u q.1 q.2 i = Thermal.trace u y.1 y.2 b (coord y.1 y.2 b + s) i := by
  have h := Continuum.shifted (fun t x _ => u t x i) y b s
  cases b <;> exact congrFun h 0

variable [Fintype P]

def source (g : P → EOS) (k : P → P → ℝ) (i : P) (q : P → State D) : Component → ℝ
  | .mass => 0
  | .momentum a => -PhaseDrag.force (vel q) k i a
  | .energy => PhaseDrag.heat (vel q) k i - PhaseDrag.lap k (temp g q) i -
      dot (q i).v (PhaseDrag.force (vel q) k i)
  | .entropy => ContinuumEntropy.production g q k k i

def Weak (g : P → EOS) (k : P → P → ℝ) (u : Fluid P) : Prop :=
  ∀ (μ : Measure Event) [μ.IsAddHaarMeasure] (i : P) (m : Component) (φ : Probe),
    TestBalance μ (fun b y => current (g i) b (u y.1 y.2 i) m)
      (fun y => source g k i (u y.1 y.2) m) φ

variable {g : P → EOS} {k : P → P → ℝ} {u : Fluid P} {y : Event} {r : Slot → P → Rates D}

theorem component_deriv (h : Local g k u y.1 y.2 r) (i : P) (m : Component) (b : Slot) :
    HasDerivAt (fun s => current (g i) b (Thermal.trace u y.1 y.2 b s i) m)
      (change (g i) b (u y.1 y.2 i) (r b i) m) (coord y.1 y.2 b) := by
  have a := h.lines b i
  cases m with
  | mass => exact a.mass_eq
  | momentum d => exact a.mom_eq d
  | energy => exact a.energy_eq
  | entropy =>
    simpa only [base,current,change,Continuum.current,Continuum.change,temp] using
      ContinuumEntropy.current_deriv a (h.primitive b i).1 (h.primitive b i).2

theorem directional (h : Local g k u y.1 y.2 r) (i : P) (m : Component) (b : Slot) :
    HasLineDerivAt ℝ (fun p : Event => current (g i) b (u p.1 p.2 i) m)
      (change (g i) b (u y.1 y.2 i) (r b i) m) y (direction4 b) := by
  have hq := (hasDerivAt_id' (0:ℝ)).const_add (coord y.1 y.2 b)
  have hd := component_deriv (y:=y) h i m b
  unfold HasLineDerivAt
  simp only [shifted]
  simpa [Function.comp_def] using
    (show HasDerivAt _ _ (coord y.1 y.2 b + 0) from by simpa using hd).comp (0:ℝ) hq

theorem divergence (h : Local g k u y.1 y.2 r) (i : P) (m : Component) :
    (∑ b, change (g i) b (u y.1 y.2 i) (r b i) m) = source g k i (u y.1 y.2) m := by
  cases m with
  | mass => exact h.pde.mass_eq i
  | momentum a => exact h.pde.mom_eq i a
  | energy => exact h.pde.energy_eq i
  | entropy =>
    rw [source,←(Thermal.entropy h).1 i]
    exact sum_congr rfl fun b _ =>
      (component_deriv (y:=y) h i .entropy b).deriv.symm

theorem weak_of_local {R : Event → Slot → P → Rates D}
    (h : ∀ y : Event, 0 < y.1 → Local g k u y.1 y.2 (R y))
    (hu : ∀ i (y : Event), 0 < y.1 → RegularAt (fun p _ => u p.1 p.2 i) y 0)
    (hr : ∀ i b (y : Event), 0 < y.1 → RegularRate (fun p => R p b i) y) :
    Weak g k u := by
  intro μ _ i m φ
  exact integrate μ φ _ (fun b y => change (g i) b (u y.1 y.2 i) (R y b i) m) _
    (fun b y hy => Continuum.current_cont (hu i y hy) (fun _ => g i) b m)
    (fun b y hy => Continuum.change_cont (hu i y hy) (hr i b y hy) (fun _ => g i) b m)
    (fun b y hy => directional (y:=y) (h y hy) i m b)
    (fun y hy => divergence (y:=y) (h y hy) i m)

variable {z : ℝ → P → ℝ}

theorem regular (g : P → EOS) (b : ℝ) (hs : Shear k z) (i : P) (ht : 0 ≤ y.1) :
    RegularAt (fun p _ => flow g b z p.1 p.2 i) y 0 := by
  have hv : ContinuousAt (fun p : Event => z p.1 i) y :=
    (hs.evolution _ ht i).continuousAt.comp continuousAt_fst
  have hp := keep_rate ((((hs.evolution _ ht i).pow 2).div_const 2).const_sub 2)
    (positive (hs.bounded _ ht i))
  refine ⟨continuousAt_const,(hp.continuousAt.comp continuousAt_fst).const_mul _,fun a => ?_⟩
  fin_cases a <;> simp [flow,parcel,baseFlow] <;> first | exact hv | fun_prop

theorem rates_cont (hs : Shear k z) (i : P) (b : Slot) (ht : 0 ≤ y.1) :
    RegularRate (fun p => rates k (z p.1) p.2 b i) y := by
  have hv (j : P) : ContinuousAt (fun p : Event => z p.1 j) y :=
    (hs.evolution _ ht j).continuousAt.comp continuousAt_fst
  have ha : ContinuousAt (fun p : Event => -PhaseDrag.lap k (z p.1) i) y := by
    have h : Continuous (fun w : P → ℝ => -PhaseDrag.lap k w i) := by
      unfold PhaseDrag.lap
      fun_prop
    exact h.continuousAt.comp (continuousAt_pi.mpr hv)
  cases b with
  | none =>
    have h (a : D) : ContinuousAt (fun p : Event => ![0,-PhaseDrag.lap k (z p.1) i,0] a) y := by
      fin_cases a <;> simp <;> first | exact ha | exact continuousAt_const
    exact ⟨continuousAt_const,h,continuousAt_const,h⟩
  | some a =>
    refine ⟨continuousAt_const,fun _ => continuousAt_const,continuousAt_const,fun d => ?_⟩
    by_cases h : a=2 <;> fin_cases d <;> simp [rates,spaceRate,h] <;> fun_prop

theorem weak (hc : ∀ i, (g i).cv = 1) (hk : PhaseDrag.Law k) (b : ℝ) (hs : Shear k z) :
    Weak g k (flow g b z) :=
  weak_of_local (R:=fun p => rates k (z p.1) p.2)
    (fun y hy => classical hc hk b hs hy.le y.2)
    (fun i _ hy => regular g b hs i hy.le)
    (fun i d _ hy => rates_cont hs i d hy.le)

end Kasumi.Thermal.Distribution
#print axioms Kasumi.Thermal.Distribution.shifted
#print axioms Kasumi.Thermal.Distribution.component_deriv
#print axioms Kasumi.Thermal.Distribution.directional
#print axioms Kasumi.Thermal.Distribution.divergence
#print axioms Kasumi.Thermal.Distribution.weak_of_local
#print axioms Kasumi.Thermal.Distribution.regular
#print axioms Kasumi.Thermal.Distribution.rates_cont
#print axioms Kasumi.Thermal.Distribution.weak
