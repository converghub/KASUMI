import wave_heat_bulk

/-! WP53. Invariance under the closed exchange equations.

The two co-moving energies need not be specified by a common ignition
path. Their sum is determined by the transport equations. This proves
equality of the tested thermal ledger without identifying either energy
or requiring the two ignition parameters to coincide. -/
noncomputable section
namespace Kasumi.Drive.Heating
open General Coupled Set Metric MeasureTheory Validation.Moving
open scoped ENNReal

section

open Ignition.Piecewise

variable (M Y Z : ℝ) {b a x δ η : ℝ} {p q : Active.Mixed}

theorem same_mechanics (h : Onset.Closed (wave x) M Y Z b a δ p)
    (c : Bool) (i : Axial.Species) :
    let f := (Onset.background (wave x) M Y Z b a).field c i
    (p.field c i).v = f.v ∧ (p.field c i).τ = f.τ ∧ (p.field c i).pressure = f.pressure := by
  by_cases u : i = Onset.liquid ∨ i = Onset.solid
  · rw [h.rows.mechanics c i u]
    exact ⟨rfl,rfl,rfl⟩
  rw [(h.fixed c i (not_or.mp u).1 (not_or.mp u).2).1]
  exact ⟨rfl,rfl,rfl⟩

theorem same_bulk (h : Onset.Closed (wave x) M Y Z b a δ p) :
    let g := Onset.background (wave x) M Y Z b a
    p.compression = g.compression ∧ p.drag = g.drag ∧ p.visc = g.visc := by
  have v := fun c i => (same_mechanics M Y Z h c i).1
  have w := fun c i => (same_mechanics M Y Z h c i).2.1
  have d := fun c i => (same_mechanics M Y Z h c i).2.2
  have grad (c : Bool) (i : Axial.Species) : (p.field c i).grad =
      ((Onset.background (wave x) M Y Z b a).field c i).grad := by
    unfold Bulk.Field.grad
    rw [v]
  have ht : p.transfer = (Onset.background (wave x) M Y Z b a).transfer := h.data.2.2.2.1
  have hs : p.phase = (Onset.background (wave x) M Y Z b a).phase := h.data.2.2.1
  refine ⟨funext fun c => funext fun y => ?_,funext fun c => funext fun y => ?_,
    funext fun k => funext fun c => funext fun y => ?_⟩
  · simp only [Flow.compression,Bulk.Point.compression,Flow.atPoint,Bulk.Field.compression,
      grad,d]
  · simp only [Flow.drag,Bulk.Point.velocity,Flow.atPoint,ht,v]
  · simp only [Flow.visc,General.loss,Flow.solid,Bulk.Point.viscous,Flow.atPoint,
      Bulk.Field.viscous,grad,hs,w]

theorem same_face_heat (h : Onset.Closed (wave x) M Y Z b a δ p)
    (y : Vec) (i : Axial.Species) :
    let u := p.face y i
    let v := (Onset.background (wave x) M Y Z b a).face y i
    u.compression = v.compression ∧ u.shock = v.shock ∧ u.slip = v.slip := by
  dsimp only
  by_cases hi : i = Onset.liquid ∨ i = Onset.solid
  · have h₁ : (p.face y i).mode = .through := h.rows.mode y i hi
    have h₂ : ((Onset.background (wave x) M Y Z b a).face y i).mode = .through :=
      (Onset.pair (wave x) M Y Z b a).mode y i hi
    simp [Face.Pair.compression,Face.Pair.shock,Face.Pair.slip,h₁,h₂]
  have hm : p.mode = (Onset.background (wave x) M Y Z b a).mode := h.data.2.1
  have hu := fun c => h.fixed c i (not_or.mp hi).1 (not_or.mp hi).2
  have e : p.face y i = (Onset.background (wave x) M Y Z b a).face y i := by
    dsimp only [Flow.face]
    rw [h.rows.geometry,hm,(hu _).1,(hu _).2,(hu _).1,(hu _).2]
  rw [e]
  exact ⟨rfl,rfl,rfl⟩

theorem same_sheets (h : Onset.Closed (wave x) M Y Z b a δ p) :
    let g := Onset.background (wave x) M Y Z b a
    p.press = g.press ∧ p.shock = g.shock ∧ p.slip = g.slip :=
  ⟨funext fun y => Finset.sum_congr rfl fun i _ => (same_face_heat M Y Z h y i).1,
   funext fun y => Finset.sum_congr rfl fun i _ => (same_face_heat M Y Z h y i).2.1,
   funext fun y => Finset.sum_congr rfl fun i _ => (same_face_heat M Y Z h y i).2.2⟩

/-- The closed equations prescribe an exchange between the liquid and
the solid. Their summed energy on either cell is fixed for all times. -/
theorem pair_energy (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h : Onset.Closed (wave x) M Y Z b a δ p)
    (c : Bool) (y : X) (hy : y ∈ closure (p.geo.cell c)) :
    (p.field c Onset.liquid).e y + (p.field c Onset.solid).e y = 2*(1+b^2*y 0) + 1 := by
  have s := Onset.solution (wave x) M Y Z hb ha
  have k := Onset.partition (wave x) M Y Z b a
  rw [h.rows.geometry,← Onset.actual_region] at hy
  obtain ⟨h₁,h₂,_⟩ := two_values (Ignition.Piecewise.consistent k s) (Onset.pair (wave x) M Y Z b a) s
    h.rows (fill k s.cover) hy
  rw [h₁,h₂]
  unfold Ignition.base
  ring

theorem thermal_site (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h : Onset.Closed (wave x) M Y Z b a δ p)
    (c : Bool) (y : X) (hy : y ∈ closure (p.geo.cell c)) (k : Slot) (i : Axial.Species) :
    let g := Onset.background (wave x) M Y Z b a
    (p.field c i).thermal k y = (g.field c i).thermal k y +
      Carrier.stream b M k y * Carrier.increment Onset.liquid Onset.solid
        (Ignition.Piecewise.offset b p Onset.liquid c) i y := by
  dsimp only
  by_cases hi : i = Onset.liquid ∨ i = Onset.solid
  · have d := Onset.pair (wave x) M Y Z b a
    have e : Ignition.Piecewise.offset b p i c y = Carrier.increment Onset.liquid Onset.solid
        (Ignition.Piecewise.offset b p Onset.liquid c) i y := by
      have u := pair_energy M Y Z hb ha h c y hy
      have hn := d.apart
      rcases hi with rfl|rfl
      · simp [Carrier.increment,hn]
      simp [Carrier.increment,Ne.symm hn,Ignition.Piecewise.offset,Ignition.base]
      linarith
    rw [as_increment d h.rows c hi]
    simp only [Bulk.Field.thermal,Carrier.addE]
    have mass := congrFun (congrFun (Carrier.stream_eq d c hi) k) y
    rw [← mass,← e]
    change (Onset.background (wave x) M Y Z b a |>.field c i).mass k y * _ + _ = _
    ring
  rw [(h.fixed c i (not_or.mp hi).1 (not_or.mp hi).2).1]
  simp [Carrier.increment,(not_or.mp hi).1,(not_or.mp hi).2]

end

section

variable (M Y Z : ℝ) {b a x δ : ℝ} {p : Active.Mixed}

theorem same_current (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h : Onset.Closed (wave x) M Y Z b a δ p)
    (c : Bool) (y : X) (hy : y ∈ closure (p.geo.cell c)) (k : Slot) :
    p.sumCurrent Bulk.Field.thermal c k y =
      (field M Y Z b a x).sumCurrent Bulk.Field.thermal c k y := by
  let v := Trigger.path b M (wave x).Q (1/8)
  let w := Ignition.source b M (wave x).Q (1/8) v
  have e := Carrier.thermal_sum (Onset.pair (wave x) M Y Z b a) v w
  unfold field Onset.flow Ignition.trial
  rw [show (Carrier.shift (Onset.background (wave x) M Y Z b a) Onset.liquid Onset.solid
    (Trigger.path b M (wave x).Q (1/8)) _).sumCurrent Bulk.Field.thermal = _ from e]
  simp only [Flow.sumCurrent,thermal_site M Y Z hb ha h c y hy k,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  simp [Carrier.increment,Finset.sum_add_distrib]

theorem same_term (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h : Onset.Closed (wave x) M Y Z b a δ p) (φ : Scalar) (k : Slot) :
    p.term φ k = (field M Y Z b a x).term φ k := by
  have e : p.geo = (shape M x) := h.rows.geometry
  unfold Flow.term
  rw [e]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun c _ =>
    setIntegral_congr_fun (cell_measurable M x c) ?_)
  intro y hy
  have hs : y ∈ closure (p.geo.cell c) := by rw [e]; exact subset_closure hy
  exact congrArg (fun z => z * dx k φ y) (same_current M Y Z hb ha h c y hs k)

theorem same_reversible (h : Onset.Closed (wave x) M Y Z b a δ p) (φ : Scalar) :
    p.reversible φ = (field M Y Z b a x).reversible φ := by
  let v := Trigger.path b M (wave x).Q (1/8)
  let w := Ignition.source b M (wave x).Q (1/8) v
  have e := Carrier.reversible (Onset.pair (wave x) M Y Z b a) v w φ
  refine Eq.trans ?_ e.symm
  rw [Flow.reversible,Flow.reversible,h.rows.geometry,(same_bulk M Y Z h).1,
    (same_sheets M Y Z h).1]

theorem same_eight (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h : Onset.Closed (wave x) M Y Z b a δ p) (φ : Scalar) (d : Readouts) :
    p.eight φ d = (field M Y Z b a x).eight φ d := by
  have hg : p.geo = (field M Y Z b a x).geo := h.rows.geometry
  have hd : p.drag = (field M Y Z b a x).drag := (same_bulk M Y Z h).2.1
  have hv : p.visc = (field M Y Z b a x).visc := (same_bulk M Y Z h).2.2
  let v := Trigger.path b M (wave x).Q (1/8)
  let w := Ignition.source b M (wave x).Q (1/8) v
  have e := Carrier.sheets (Onset.pair (wave x) M Y Z b a) v w
  have hs : p.shock = (field M Y Z b a x).shock :=
    (same_sheets M Y Z h).2.1.trans e.2.1.symm
  have hl : p.slip = (field M Y Z b a x).slip :=
    (same_sheets M Y Z h).2.2.trans e.2.2.symm
  simp only [Flow.eight,hg,hd,hv,hs,hl,Flow.growth,same_term M Y Z hb ha h]

/-- Equality of the thermal observables applies even if the two ignition
parameters differ and neither state is selected from a prescribed path. -/
theorem invariant {q : Active.Mixed} {η : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h : Onset.Closed (wave x) M Y Z b a δ p)
    (g : Onset.Closed (wave x) M Y Z b a η q) (φ : Scalar) :
    p.growth φ = q.growth φ ∧ p.outflow φ = q.outflow φ ∧
    p.reversible φ = q.reversible φ ∧ ∀ d, p.eight φ d = q.eight φ d := by
  have h₁ := same_term M Y Z hb ha h φ
  have h₂ := same_term M Y Z hb ha g φ
  exact ⟨(h₁ 0).trans (h₂ 0).symm,Finset.sum_congr rfl fun j _ =>
    (h₁ j.succ).trans (h₂ j.succ).symm,
    (same_reversible M Y Z h φ).trans (same_reversible M Y Z g φ).symm,
    fun d => (same_eight M Y Z hb ha h φ d).trans (same_eight M Y Z hb ha g φ d).symm⟩

end

end Kasumi.Drive.Heating
end

#print axioms Kasumi.Drive.Heating.same_mechanics
#print axioms Kasumi.Drive.Heating.same_bulk
#print axioms Kasumi.Drive.Heating.same_face_heat
#print axioms Kasumi.Drive.Heating.same_sheets
#print axioms Kasumi.Drive.Heating.pair_energy
#print axioms Kasumi.Drive.Heating.thermal_site
#print axioms Kasumi.Drive.Heating.same_current
#print axioms Kasumi.Drive.Heating.same_term
#print axioms Kasumi.Drive.Heating.same_reversible
#print axioms Kasumi.Drive.Heating.same_eight
#print axioms Kasumi.Drive.Heating.invariant
