import ContinuumPDE
import ContinuumTest

/-! Weak form, including the physical entropy current of each phase. -/
noncomputable section
namespace Kasumi.Continuum
open EulerRay Finset MeasureTheory PhaseAffine

inductive Component
  | mass | momentum (a : D) | energy | entropy

def current (g : Medium) (i : D) (b : Slot) (q : Q) : Component → ℝ
  | .mass => mass (axis b) (q i)
  | .momentum a => mom (g i) (axis b) (q i) a
  | .energy => total (g i) (axis b) (q i)
  | .entropy => ContinuumEntropy.current (g i) (axis b) (q i)

def source (g : Medium) (K : Closure) (i : D) (q : Q) : Component → ℝ
  | .mass => 0
  | .momentum a => -PhaseDrag.force (vel q) (dragLaw g K q) i a
  | .energy => PhaseDrag.heat (vel q) (dragLaw g K q) i -
      PhaseDrag.lap exchangeLaw (temp g q) i -
      dot (q i).v (PhaseDrag.force (vel q) (dragLaw g K q) i)
  | .entropy => ContinuumEntropy.production g q (dragLaw g K q) exchangeLaw i

def change (g : Medium) (i : D) (b : Slot) (q : Q) (r : Rates D) : Component → ℝ
  | .mass => r.dm
  | .momentum a => r.dp a
  | .energy => r.dE
  | .entropy =>
      ContinuumEntropy.entropy (g i) (q i)*r.dm +
      (value (g i) (axis b) (q i) r + FrontHeat.p (g i) (q i) * dot (axis b).ν r.dv -
        (FrontHeat.U (g i) (q i) + FrontHeat.p (g i) (q i)) / (q i).ρ * r.dm) / temp g q i

def Weak (g : Medium) (K : Closure) (u : Field) : Prop :=
  ∀ (μ : Measure Event) [μ.IsAddHaarMeasure] (i : D) (m : Component) (φ : Probe),
    TestBalance μ (fun b z => current g i b (u z.1 z.2) m)
      (fun z => source g K i (u z.1 z.2) m) φ

theorem shifted (u : Field) (z : Event) (b : Slot) (s : ℝ) :
    let q := z + s • direction4 b
    u q.1 q.2 = restrict u z.1 z.2 b (coord z.1 z.2 b + s) := by
  cases b with
  | none => simp [Prod.smul_mk,direction4,restrict,coord]
  | some b =>
    have hx : z.2 + s • (fun a : D => if a=b then (1:ℝ) else 0) =
        Function.update z.2 b (z.2 b + s) := by
      funext a
      by_cases h : a=b
      · subst a; simp
      simp [h,Function.update_of_ne]
    simp [Prod.smul_mk,direction4,restrict,coord,hx]

variable {g : Medium} {K : Closure} {u : Field} {z : Event} {r : Slot → D → Rates D}

theorem component_deriv (h : Balance g K u z.1 z.2 r) (i : D) (m : Component) (b : Slot) :
    HasDerivAt (fun s => current g i b (restrict u z.1 z.2 b s) m)
      (change g i b (u z.1 z.2) (r b i) m) (coord z.1 z.2 b) := by
  have a := h.derivatives b i
  cases m with
  | mass => exact a.mass_eq
  | momentum k => exact a.mom_eq k
  | energy => exact a.energy_eq
  | entropy =>
    simpa only [trace_eq,current,change,temp] using
      ContinuumEntropy.current_deriv a (h.primitive b i).1 (h.primitive b i).2

theorem directional (h : Balance g K u z.1 z.2 r) (i : D) (m : Component) (b : Slot) :
    HasLineDerivAt ℝ (fun p : Event => current g i b (u p.1 p.2) m)
      (change g i b (u z.1 z.2) (r b i) m) z (direction4 b) := by
  have hq := (hasDerivAt_id' (0:ℝ)).const_add (coord z.1 z.2 b)
  have hd := component_deriv (z:=z) h i m b
  unfold HasLineDerivAt
  simp only [shifted]
  simpa [Function.comp_def] using
    (show HasDerivAt _ _ (coord z.1 z.2 b + 0) from by simpa using hd).comp (0:ℝ) hq

theorem divergence (h : Balance g K u z.1 z.2 r) (i : D) (m : Component) :
    (∑ b, change g i b (u z.1 z.2) (r b i) m) = source g K i (u z.1 z.2) m := by
  cases m with
  | mass => exact h.conservative.mass_eq i
  | momentum a => exact h.conservative.mom_eq i a
  | energy => exact h.conservative.energy_eq i
  | entropy =>
    have e := (ContinuumEntropy.balance h.conservative (trace_eq _ _ _)
      h.derivatives h.primitive).1 i
    rw [source,←e]
    exact sum_congr rfl fun b _ =>
      (component_deriv (z:=z) h i .entropy b).deriv.symm

theorem weak_of_balance {R : Event → Slot → D → Rates D}
    (h : ∀ z : Event, 0 < z.1 → Balance g K u z.1 z.2 (R z))
    (hc : ∀ i b m, interiorCont fun z => current g i b (u z.1 z.2) m)
    (hr : ∀ i b m, interiorCont fun z => change g i b (u z.1 z.2) (R z b i) m) :
    Weak g K u := by
  intro μ _ i m φ
  exact integrate μ φ _ _ _ (fun b => hc i b m) (fun b => hr i b m)
    (fun b z hz => directional (z:=z) (h z hz) i m b)
    (fun z hz => divergence (z:=z) (h z hz) i m)

end Kasumi.Continuum
#print axioms Kasumi.Continuum.shifted
#print axioms Kasumi.Continuum.component_deriv
#print axioms Kasumi.Continuum.directional
#print axioms Kasumi.Continuum.divergence
#print axioms Kasumi.Continuum.weak_of_balance
