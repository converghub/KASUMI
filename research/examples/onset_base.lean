import positive_slide
import ignition
import evolve_shear
import ignition_cells

/-! A connected, positive-energy eleven-constituent solution with a moving front. -/
noncomputable section

namespace Kasumi.Onset
open General Coupled MeasureTheory Set
open General.Axial

def liquid : Species := .inr (0,true)
def solid : Species := .inr (3,true)
def weight : Scalar := fun _ => 1

variable (q : Shock.Strength) (M Y Z b a : ℝ)

/-- The two shear amplitudes are prescribed independently of the test
function and wave strength. The reaction uses the same constant weight
for every pair, including the gas. -/
def seed := (Active.base q M Y Z).overlay b a M
def background := PositiveSlide.warm (M-q.Q)
  (link (M-q.Q) weight receiver (seed q M Y Z b a))

def flow (δ : ℝ) (w : Scalar) :=
  Ignition.trial (background q M Y Z b a) liquid solid b M q.Q δ w

theorem pair : Carrier.Pair (background q M Y Z b a) liquid solid b M where
  apart := by decide
  rho := by rintro c i (rfl|rfl) x <;> rfl
  vel := by rintro c i (rfl|rfl) x j <;> rfl
  energy := by
    rintro c i (rfl|rfl) x <;>
      change 1+b^2*x 0+0 = 1+b^2*x 0 <;> rw [add_zero]
  mode := by rintro y i (rfl|rfl) <;> rfl

theorem zones : (background q M Y Z b a).geo.zone = univ := rfl

theorem measurable (c : Bool) :
    MeasurableSet ((background q M Y Z b a).geo.cell c) :=
  (MovingGraph.cells_open (Shock.plane (M-q.Q)) c).measurableSet

theorem phases (δ : ℝ) (w : Scalar) (c : Bool) :
    let z := flow q M Y Z b a δ w
    z.phase c gas = .gas ∧ z.phase c liquid = .liquid ∧ z.phase c solid = .solid ∧
    (z.field c solid).W = fun A => 2/2 * contract A A := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem connected (δ : ℝ) (w : Scalar) :
    Connected (seed q M Y Z b a) (flow q M Y Z b a δ w) := by
  apply Axial.connected (p := seed q M Y Z b a) (M-q.Q) receiver
    (k := weight) (fun _ => one_pos) gas receiver
  intro c x
  exact separated q M Y Z (fun _ => 0) 0 0 c x

theorem coefficient {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    Real.sqrt (2*r*x^2 / (2*r)) = x := by
  rw [mul_div_cancel_left₀ _ (by positivity),Real.sqrt_sq hx]

variable {b a}
theorem realize (hb : 0 ≤ b) (ha : 0 ≤ a) (ψ : Scalar)
    (h : 0 < (Active.base q M Y Z).geo.window ψ) :
    let r := (Active.base q M Y Z).geo.window ψ
    let u := 2*r*b^2
    let D := u + 2*r*a^2
    seed q M Y Z b a = initial q M Y Z ψ D u ∧
    background q M Y Z b a = PositiveSlide.full q M Y Z ψ D u weight := by
  dsimp only
  have e : seed q M Y Z b a = initial q M Y Z ψ
      (2*(Active.base q M Y Z).geo.window ψ*b^2 + 2*(Active.base q M Y Z).geo.window ψ*a^2)
      (2*(Active.base q M Y Z).geo.window ψ*b^2) := by
    unfold seed initial Active.family Active.amp
    rw [add_sub_cancel_left,coefficient h ha,coefficient h hb]
  exact ⟨e,congrArg (fun s => PositiveSlide.warm (M-q.Q)
    (link (M-q.Q) weight receiver s)) e⟩

end Kasumi.Onset

namespace Kasumi.Onset
open General Coupled MeasureTheory Set
open General.Axial Ignition.Piecewise

variable (q : Shock.Strength) (M Y Z b a : ℝ)

theorem partition : Partition (background q M Y Z b a).geo :=
  ⟨rfl,measurable q M Y Z b a⟩

theorem center : Shock.event q M 1 = Trigger.terminal M q.Q := by
  obtain ⟨t,x,y,z⟩ := Shock.position q M 1
  rw [mul_one] at x
  funext i
  fin_cases i
  · exact t
  · exact x
  · exact y
  · exact z

theorem front_values (δ : ℝ) :
    let x := Shock.event q M 1
    Trigger.path b M q.Q δ x = 1/64 + δ/4 ∧ Trigger.power b M q.Q δ x = 1/32 + δ/4 := by
  rw [center]
  exact ⟨Trigger.path_center b M q.Q δ rfl rfl rfl rfl,
    Trigger.power_center b M q.Q δ rfl rfl rfl rfl⟩

theorem material (δ : ℝ) (w : Scalar) (c : Bool) (t : ℝ) (A : Vec) :
    let f := (flow q M Y Z b a δ w).field c solid
    let m := Evolve.Moving.distortion b M
    let x : X := ![t,m t A 0,m t A 1,m t A 2]
    HasDerivAt (fun s => m s A) (f.v x) t ∧
    Evolve.Solid.gradient m t A = f.F x ∧ jac (f.F x) = 1 ∧ (0 < t → 0 < b → f.F x 0 1 ≠ 0) := by
  dsimp only
  refine ⟨?_, Evolve.Moving.material_gradient b M t A, Shear.orientation 2 b M _, ?_⟩
  · have f : ((flow q M Y Z b a δ w).field c solid).v
        ![t,Evolve.Moving.distortion b M t A 0,Evolve.Moving.distortion b M t A 1,
          Evolve.Moving.distortion b M t A 2] = ![M+b*A 1,0,0] := by
      funext i
      fin_cases i <;> rfl
    rw [f]
    exact Evolve.Moving.motion_rate b M t A
  intro ht hb
  change shearMap (b*t) 0 1 ≠ 0
  simpa [shearMap,shearGrad,eye] using (mul_pos hb ht).ne'

variable {b a}

theorem event (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M) (δ : ℝ) (w : Scalar) (t : ℝ) :
    let z := flow q M Y Z b a δ w
    let x := Shock.event q M t
    let f := z.field false gas
    Shock.mach f (z.entropy false gas) x = M ∧
    (f.v x 0 - (M-q.Q)) / Shock.sound (f.ρ x) (z.entropy false gas x) = q.Q ∧
    Shock.curl f x = ![0,Y,Z] ∧ Shock.curl (z.field true gas) x = ![0,Y/q.R,Z/q.R] ∧
    z.shock (Shock.axis t) = q.loss := by
  obtain ⟨ψ,_,_,_,_,hw,_⟩ := Active.sample q M Y Z 1 one_pos
  let p := background q M Y Z b a
  have hj (c : Bool) := Carrier.unchanged (l := liquid) (h := solid) (i := gas) p
    w (Ignition.source b M q.Q δ w) c (by decide) (by decide)
  have hs := (Carrier.sheets (pair q M Y Z b a) w (Ignition.source b M q.Q δ w)).2.1
  dsimp only [flow,Ignition.trial]
  unfold p at hj
  rw [hs,(hj false).1,(hj false).2.1,(hj true).1,(realize q M Y Z hb ha ψ hw).2]
  let u := 2*(Active.base q M Y Z).geo.window ψ*b^2
  let D := u+2*(Active.base q M Y Z).geo.window ψ*a^2
  have he (c : Bool) := PositiveSlide.unchanged (M-q.Q) (linked q M Y Z ψ D u weight)
    c gas (by intro j;simp [gas])
  rw [(PositiveSlide.surfaces q M Y Z ψ D u weight).2.1]
  unfold PositiveSlide.full
  rw [(he false).1,(he false).2,(he true).1]
  exact Axial.event q M Y Z ψ D u t hM weight

theorem warm (hb : 0 ≤ b) (ha : 0 ≤ a) (c : Bool) (i : Species) (x : X) (ht : 0 ≤ x 0) :
    0 < ((background q M Y Z b a).field c i).e x := by
  obtain ⟨ψ,_,_,_,_,hw,_⟩ := Active.sample q M Y Z 1 one_pos
  rw [(realize q M Y Z hb ha ψ hw).2]
  exact PositiveSlide.positive _ _ _ _ _ _ _ _ c i x ht

theorem positive (hb : 0 ≤ b) (ha : 0 ≤ a) {δ : ℝ} {w : Scalar}
    (h : Ignition.History b M q.Q δ w) (hd : 0 ≤ δ) (hu : δ ≤ 1/4) (c : Bool)
    (i : Species) (x : X) (ht : 0 ≤ x 0) : 0 < ((flow q M Y Z b a δ w).field c i).e x := by
  have v := Ignition.physical (pair q M Y Z b a) h hd hu c ht
  by_cases hi : i = liquid
  · exact hi.symm ▸ v.1
  by_cases hj : i = solid
  · subst i
    exact v.1.trans v.2.1
  unfold flow Ignition.trial
  rw [(Carrier.unchanged _ _ _ _ hi hj).1]
  exact warm q M Y Z hb ha c i x ht

end Kasumi.Onset

namespace Kasumi.Onset
open General Coupled MeasureTheory Set Filter
open General.Axial

variable (q : Shock.Strength) (M Y Z : ℝ) {b a δ : ℝ} {w φ : Scalar}

theorem admissible (hb : 0 ≤ b) (ha : 0 ≤ a) (t : Test univ φ) :
    Admissible (background q M Y Z b a) φ := by
  obtain ⟨ψ,_,_,_,_,hw,_⟩ := Active.sample q M Y Z 1 one_pos
  rw [(realize q M Y Z hb ha ψ hw).2]
  apply PositiveSlide.admissible
  exact (weak receiver (layers_initial _ _ _ _ _ _ _) (flat_const 1) (fun _ => zero_le_one)
    (admissible_overlay (Active.admissible q M Y Z t) _ _ _)).1

theorem solution (hb : 0 ≤ b) (ha : 0 ≤ a) : Solution (background q M Y Z b a) := by
  obtain ⟨ψ,he,_⟩ := Active.sample q M Y Z 1 one_pos
  exact (admissible q M Y Z hb ha he.test).localLaws

theorem universal (hb : 0 ≤ b) (ha : 0 ≤ a) (hw : Ignition.History b M q.Q δ w)
    (t : Test univ φ) :
    let z := flow q M Y Z b a δ w
    Admissible z φ ∧ WeakSystem z φ ∧
    ∀ d, ∑ i, z.eight φ d i = d.stopped + z.outflow φ - z.reversible φ := by
  have v : Admissible (flow q M Y Z b a δ w) φ :=
    Carrier.admissible (pair q M Y Z b a) (admissible q M Y Z hb ha t)
      hw.smooth (r := Ignition.source b M q.Q δ w) (fun _ => Eventually.of_forall hw.balance)
  exact ⟨v,weak_system v.localLaws v.traces v.test v.finite,
    eight_balance v.localLaws v.test v.finite⟩

theorem identical (hb : 0 ≤ b) (ha : 0 ≤ a) (t : Test univ φ) (δ ε : ℝ) (w v : Scalar) :
    let z := flow q M Y Z b a δ w
    let y := flow q M Y Z b a ε v
    WeakSystem z φ ∧ z.snapshot = y.snapshot ∧
      z.compression = y.compression ∧ z.drag = y.drag ∧ z.visc = y.visc ∧
      z.press = y.press ∧ z.shock = y.shock ∧ z.slip = y.slip ∧
      ∀ d, z.eight φ d = y.eight φ d := by
  have d := pair q M Y Z b a
  have s := admissible q M Y Z hb ha t
  obtain ⟨j,k,c,i,l,r,n,e,f⟩ := Ignition.observed d s q.Q δ ε w v
  obtain ⟨_,_,u₁,u₂,u₃,u₄,u₅,u₆,u₇⟩ := Ignition.observed d s q.Q ε δ v w
  exact ⟨j,k,c.trans u₁.symm,i.trans u₂.symm,l.trans u₃.symm,r.trans u₄.symm,
    n.trans u₅.symm,e.trans u₆.symm,fun D => (f D).trans (u₇ D).symm⟩

theorem window (hb : 0 < b) (ha : 0 ≤ a) :
    ∃ φ, Test univ φ ∧ (∀ x, 0 ≤ φ x) ∧ tsupport φ ⊆ Active.region q M ∧
      φ (Shock.event q M 1) = 1 ∧
      ∀ δ w d i, physical i → 0 < (flow q M Y Z b a δ w).eight φ d i := by
  obtain ⟨ψ,he,hn,hr,hev,hw,hlit⟩ := Active.sample q M Y Z 1 one_pos
  refine ⟨ψ,he.test,hn,hr,hev,fun δ w d i hi => ?_⟩
  let r := (Active.base q M Y Z).geo.window ψ
  let u := 2*r*b^2
  let D := u+2*r*a^2
  have hu : u ∈ Icc 0 D := by
    unfold D u r
    exact ⟨by positivity, le_add_of_nonneg_right (by positivity)⟩
  have hD : 0 < D := by unfold D u r; positivity
  have ad := (admissible q M Y Z hb.le ha he.test)
  unfold flow Ignition.trial
  rw [Carrier.eight (pair q M Y Z b a) ad.localLaws ad.test,
    (realize q M Y Z hb.le ha ψ hw).2,PositiveSlide.physical_eq _ _ _ _ _ _ _ _ _ _ _ hi]
  obtain ⟨f,_,h,_⟩ := Active.realized _ M he hn hw hlit hD d u hu
  have v := detected (layers_initial q M Y Z ψ D u) (flat_const 1) f.test hn hw
    (active q M Y Z ψ D u (k := weight) (fun _ => one_pos)).2
  change 0 < (linked q M Y Z ψ D u (fun _ => 1)).eight ψ d i
  rw [(ledger q M Y Z he hw (flat_const 1) d u hu).2.2.2 i]
  exact add_pos_of_pos_of_nonneg (h _ hi) (ite_nonneg v.le le_rfl)

end Kasumi.Onset

end

#print axioms Kasumi.Onset.pair
#print axioms Kasumi.Onset.zones
#print axioms Kasumi.Onset.measurable
#print axioms Kasumi.Onset.phases
#print axioms Kasumi.Onset.connected
#print axioms Kasumi.Onset.coefficient
#print axioms Kasumi.Onset.realize
#print axioms Kasumi.Onset.partition
#print axioms Kasumi.Onset.center
#print axioms Kasumi.Onset.front_values
#print axioms Kasumi.Onset.material
#print axioms Kasumi.Onset.event
#print axioms Kasumi.Onset.warm
#print axioms Kasumi.Onset.positive
#print axioms Kasumi.Onset.admissible
#print axioms Kasumi.Onset.solution
#print axioms Kasumi.Onset.universal
#print axioms Kasumi.Onset.identical
#print axioms Kasumi.Onset.window
