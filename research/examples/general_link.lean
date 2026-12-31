import GeneralFibre

/-! Supplement to WP 42. A connected example under an axial reaction
constraint. All eleven constituents including the shock gas are coupled.
The stress correction has zero strain power and vanishes at the front.
One sliding fluid receives the drag heat. Forces and energy supplies
are evaluated from the solution by the same rule at every allocation. -/
noncomputable section
namespace Kasumi.General.Axial
open Coupled Finset MeasureTheory


section Base

structure Flat (f : Scalar) : Prop where
  smooth : ContDiff ℝ 1 f
  same : ∀ x t, f (ray 1 x t) = f x

def axial (r : ℝ) : Vec := fun i => if i = 0 then r else 0

/-- F is an axial force density and H is the allocated heat density. -/
def adjust (s : ℝ) (F H : Scalar) (b : Bulk.Field) : Bulk.Field :=
  { b with
    τ := fun x i j => b.τ x i j -
      if i = 0 ∧ j = 0 then Slide.distance s x * F x else 0
    q := fun x i => b.q x i + if i = 0 then Slide.distance s x * H x else 0 }

def shifted (s : ℝ) (F H : Scalar) (p : Bulk.Point) : Bulk.Point :=
  ⟨adjust s F H p.field, p.site, p.force + axial (F p.site),
    p.energyInput + (p.velocity 0 * F p.site + H p.site)⟩

variable {I : Type*}

def pair (w : I → ℝ) (k : ℝ) (i j : I) : Vec := axial (k * (w j - w i))

variable [Fintype I]

def force (w : I → ℝ) (k : ℝ) (i : I) : ℝ := ∑ j, k * (w j - w i)
def power (w : I → ℝ) (k : ℝ) : ℝ := -(∑ i, w i * force w k i)
def deposit [DecidableEq I] (l : I) (w : I → ℝ) (k : ℝ) (i : I) : ℝ :=
  if i = l then power w k else 0

end Base

section Network

/-! Pairwise drag on the complete graph. Its power depends only
on the first two unweighted moments of the axial velocity. -/

variable {I : Type*} [Fintype I] (v : I → Vec) (R : I → I → Vec) (k : ℝ)

omit [Fintype I] in
theorem pair_paired (w : I → ℝ) : Paired (pair w k) := by
  intro i j a
  simp only [pair, axial]
  split <;> ring

theorem network_action (w : I → ℝ) (i : I) :
    actionAt (pair w k) i = axial (force w k i) := by
  funext a
  by_cases h : a = 0 <;> simp [actionAt, pair, axial, force, h]

theorem action_add (w : I → ℝ) (i : I) :
    actionAt (R + pair w k) i = actionAt R i + axial (force w k i) := by
  rw [← network_action]
  funext a
  simp only [actionAt, Pi.add_apply, sum_add_distrib]

omit [Fintype I] in
theorem work_add (i j : I) :
    workAt (R + pair (fun a => v a 0) k) v i j =
      workAt R v i j + k * (v j 0 - v i 0)^2 := by
  simp [workAt, pair, axial, mul_add, sum_add_distrib]
  ring

theorem force_cancel (w : I → ℝ) : (∑ i, force w k i) = 0 := by
  simpa only [network_action, axial, if_true] using cancel_pairs (pair_paired k w) 0

theorem supply_cancel [DecidableEq I] (l : I) (w : I → ℝ) :
    (∑ i, (w i * force w k i + deposit l w k i)) = 0 := by
  simp [sum_add_distrib, deposit, power]

theorem network_squares (w : I → ℝ) :
    power w k = (∑ i, ∑ j, k * (w j - w i)^2) / 2 := by
  let u := fun i => axial (w i)
  have eq : dragAt (pair w k) u = power w k := by
    rw [drag_formula (pair_paired k w)]
    simp [Bulk.dot, network_action, u, axial, power]
  have edge (i j : I) : workAt (pair w k) u i j = k * (w j - w i)^2 := by
    simp [workAt, pair, u, axial]
    ring
  rw [← eq]
  simp only [dragAt, edge]

theorem drag_add :
    dragAt (R + pair (fun a => v a 0) k) v = dragAt R v + power (fun a => v a 0) k := by
  simp only [dragAt, work_add, sum_add_distrib, network_squares, add_div]

theorem power_nonneg (w : I → ℝ) (hk : 0 ≤ k) : 0 ≤ power w k := by
  rw [network_squares]
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg hk (sq_nonneg _)) zero_le_two

theorem power_eq (w : I → ℝ) :
    power w k = k * ((Fintype.card I : ℝ) * (∑ i, (w i)^2) - (∑ i, w i)^2) := by
  have term (i : I) : w i * force w k i =
      w i * (k * ∑ j, w j) - k * Fintype.card I * (w i)^2 := by
    rw [force, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    ring
  simp only [power, term, sum_sub_distrib, ← sum_mul, ← mul_sum]
  ring

theorem power_pos (w : I → ℝ) (hk : 0 < k) (i j : I) (hne : w i ≠ w j) :
    0 < power w k := by
  rw [network_squares]
  refine div_pos (sum_pos' (fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg hk.le (sq_nonneg _)) ⟨i,mem_univ _,?_⟩) zero_lt_two
  exact sum_pos' (fun _ _ => mul_nonneg hk.le (sq_nonneg _))
    ⟨j,mem_univ _,mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))⟩

end Network

section Field

/-! The stress and heat corrections are affine in axial distance. Their
divergences supply the prescribed source terms. They vanish on the cut. -/

variable (s : ℝ) (F H : Scalar) (b : Bulk.Field) (x : X)

theorem momentum_eq (i : Axis) (k : Slot) :
    (adjust s F H b).momentum i k x = b.momentum i k x +
      (if k = 1 then Slide.distance s x * axial (F x) i else 0) := by
  cases k using Fin.cases with
  | zero => simp [Bulk.Field.momentum, Bulk.Field.mass, Bulk.Field.traction, adjust]
  | succ j =>
    simp only [Bulk.Field.momentum, Bulk.Field.mass, Bulk.Field.traction, Fin.cases_succ,
      Bulk.Field.stress, adjust]
    by_cases hi : i = 0 <;> fin_cases j <;> simp +decide [axial, hi]
    ring

theorem thermal_eq (k : Slot) :
    (adjust s F H b).thermal k x = b.thermal k x +
      (if k = 1 then Slide.distance s x * H x else 0) := by
  cases k using Fin.cases with
  | zero => simp [Bulk.Field.thermal, Bulk.Field.mass, adjust]
  | succ j =>
    simp only [Bulk.Field.thermal, Bulk.Field.mass, Fin.cases_succ, adjust]
    fin_cases j <;> simp +decide [add_assoc]

theorem total_eq (k : Slot) :
    (adjust s F H b).total k x = b.total k x +
      (if k = 1 then Slide.distance s x * (b.v x 0 * F x + H x) else 0) := by
  simp only [Bulk.Field.total, momentum_eq, thermal_eq, Fin.sum_univ_three]
  simp only [adjust, Bulk.Field.mass, Bulk.Field.kinetic]
  by_cases hk : k = 1 <;> simp +decide [hk, axial]
  ring

theorem trace_eq (e : ℝ) (hz : Slide.distance s x = 0) :
    traceAt (adjust s F H b) x e = traceAt b x e := by
  have eq : (adjust s F H b).stress x = b.stress x := by
    funext i j
    simp [Bulk.Field.stress, adjust, hz]
  simp only [traceAt, eq]
  simp [adjust, hz]

theorem viscous_eq (v : Flat (fun z => b.v z 0)) :
    (adjust s F H b).viscous x = b.viscous x := by
  have h : b.grad x 0 0 = 0 :=
    Coupled.Shear.unchanged (v.smooth.differentiable le_rfl x) (v.same x)
  change contract _ (b.grad x) = contract _ (b.grad x)
  simp +decide [contract, adjust, Fin.sum_univ_three, h]

theorem field_axial (f : Flat F) (i : Axis) : Flat (fun z => axial (F z) i) := by
  by_cases hi : i = 0
  · simpa [axial, hi] using f
  · simp only [axial, hi, if_false]
    exact ⟨contDiff_const, fun _ _ => rfl⟩

theorem field_power (f : Flat F) (h : Flat H) (v : Flat (fun z => b.v z 0)) :
    Flat (fun z => b.v z 0 * F z + H z) :=
  ⟨(v.smooth.mul f.smooth).add h.smooth, fun z t => by rw [v.same z t, f.same, h.same]⟩

theorem field_smooth {J K : Current} {a : Scalar} (ha : Flat a)
    (eq : ∀ z k, K k z = J k z + if k = 1 then Slide.distance s z * a z else 0)
    (k : Slot) (hb : ContDiff ℝ 1 (J k)) : ContDiff ℝ 1 (K k) := by
  rw [show K k = _ from funext fun z => eq z k]
  by_cases hk : k = 1
  · simp only [hk, if_true] at hb ⊢
    exact hb.add ((Slide.distance_c1 s).mul ha.smooth)
  · simpa only [if_neg hk, add_zero] using hb

theorem smooth_impulse (i : Axis) (k : Slot) (f : Flat F) (hb : ContDiff ℝ 1 (b.momentum i k)) :
    ContDiff ℝ 1 ((adjust s F H b).momentum i k) :=
  field_smooth s (field_axial F f i) (fun z => momentum_eq s F H b z i) k hb

theorem smooth_thermal (k : Slot) (h : Flat H) (hb : ContDiff ℝ 1 (b.thermal k)) :
    ContDiff ℝ 1 ((adjust s F H b).thermal k) :=
  field_smooth s h (thermal_eq s F H b) k hb

theorem smooth_energy (k : Slot) (f : Flat F) (h : Flat H) (v : Flat (fun z => b.v z 0))
    (hb : ContDiff ℝ 1 (b.total k)) : ContDiff ℝ 1 ((adjust s F H b).total k) :=
  field_smooth s (field_power F H b f h v) (total_eq s F H b) k hb

theorem field_diff {J K : Current} {a : Scalar} (ha : Flat a)
    (eq : ∀ z k, K k z = J k z + if k = 1 then Slide.distance s z * a z else 0)
    (k : Slot) (hb : DifferentiableAt ℝ (J k) x) : DifferentiableAt ℝ (K k) x := by
  rw [show K k = _ from funext fun z => eq z k]
  by_cases hk : k = 1
  · simp only [hk, if_true] at hb ⊢
    exact hb.add (((Slide.distance_c1 s).mul ha.smooth).differentiable le_rfl x)
  · simpa only [if_neg hk, add_zero] using hb

theorem field_div {J K : Current} {a : Scalar} (ha : Flat a)
    (eq : ∀ z k, K k z = J k z + if k = 1 then Slide.distance s z * a z else 0)
    (hb : ∀ k, DifferentiableAt ℝ (J k) x) :
    divergence K x = divergence J x + a x := by
  have deq (k : Slot) : dx k (K k) x = dx k (J k) x + if k = 1 then a x else 0 := by
    by_cases hk : k = 1
    · subst k
      rw [if_pos rfl]
      apply (along (field_diff s x ha eq 1 (hb 1)) 1).unique
      have dr : HasDerivAt (fun t => Slide.distance s (ray 1 x t)) 1 0 := by
        simpa [Slide.distance, ray, basis, Pi.single_apply] using
          (((hasDerivAt_id' (0 : ℝ)).const_add (x 1)).sub_const (s*x 0))
      simp only [eq, if_true, ha.same]
      simpa only [one_mul] using (along (hb 1) 1).add (dr.mul_const (a x))
    · have same : K k = J k := by funext z; simp [eq, hk]
      simp [same, hk]
  simp [divergence, deq, sum_add_distrib]

theorem shifted_laws (p : Bulk.Point) (f : Flat F) (h : Flat H)
    (v : Flat (fun z => p.field.v z 0)) (hp : p.Laws) : (shifted s F H p).Laws := by
  have reg := hp.regular
  refine ⟨⟨reg.potential, reg.velocity, reg.deform, reg.m, ?_, ?_⟩,
    hp.density, hp.mass, ?_, ?_, hp.piola, hp.evolution⟩
  · exact fun i k => field_diff s p.site (field_axial F f i)
      (fun z => momentum_eq s F H p.field z i) k (reg.p i k)
  · exact fun k => field_diff s p.site h (thermal_eq s F H p.field) k (reg.u k)
  · intro i
    exact (field_div s p.site (field_axial F f i) (fun z => momentum_eq s F H p.field z i)
      (reg.p i)).trans (congrArg (· + _) (hp.momentum i))
  · exact (field_div s p.site (field_power F H p.field f h v) (total_eq s F H p.field)
      (Bulk.Field.total_diff reg)).trans (congrArg (· + _) hp.energy)

end Field

section Setup

theorem flat_sub {f g : Scalar} (a : Flat f) (b : Flat g) :
    Flat (fun z => f z - g z) :=
  ⟨a.smooth.sub b.smooth, fun z t => by rw [a.same, b.same]⟩

theorem flat_mul {f g : Scalar} (a : Flat f) (b : Flat g) :
    Flat (fun z => f z * g z) :=
  ⟨a.smooth.mul b.smooth, fun z t => by rw [a.same, b.same]⟩

theorem flat_const (k : ℝ) : Flat (fun _ => k) := ⟨contDiff_const,fun _ _ => rfl⟩

variable {I C E : Type*} [MeasurableSpace E] [Fintype I]

theorem flat_sum {f : I → Scalar} (a : ∀ i, Flat (f i)) :
    Flat (fun z => ∑ i, f i z) :=
  ⟨ContDiff.sum (fun i _ => (a i).smooth),
   fun z t => sum_congr rfl fun i _ => (a i).same z t⟩

def speed (p : Flow C E I) (c : C) (x : X) (i : I) := (p.field c i).v x 0

structure Layers (p : Flow C E I) (s : ℝ) : Prop where
  axis : ∀ c i, Flat (fun z => speed p c z i)
  front : ∀ y, Slide.distance s (p.geo.point y) = 0

variable (s : ℝ) (k : Scalar) [DecidableEq I] (l : I) (p : Flow C E I)

def load (c : C) (i : I) : Scalar := fun z => force (speed p c z) (k z) i
def source (c : C) (i : I) : Scalar := fun z => deposit l (speed p c z) (k z) i
def lossRate (c : C) : Scalar := fun z => power (speed p c z) (k z)

def link : Flow C E I :=
  { p with
    field := fun c i => adjust s (load k p c i) (source k l p c i) (p.field c i)
    transfer := fun c z => p.transfer c z + pair (speed p c z) (k z)
    input := fun c z i => p.input c z i + (speed p c z i * load k p c i z + source k l p c i z) }

variable {p s k}

omit [DecidableEq I] in
theorem load_flat (h : Layers p s) (hk : Flat k) (c : C) (i : I) : Flat (load k p c i) :=
  flat_sum (f := fun j z => k z * (speed p c z j - speed p c z i))
    fun j => flat_mul hk (flat_sub (h.axis c j) (h.axis c i))

omit [DecidableEq I] in
theorem loss_flat (h : Layers p s) (hk : Flat k) (c : C) : Flat (lossRate k p c) := by
  have t := flat_sum (f := fun i z => speed p c z i * load k p c i z)
    fun i => flat_mul (h.axis c i) (load_flat h hk c i)
  exact ⟨t.smooth.neg, fun z r => congrArg Neg.neg (t.same z r)⟩

theorem source_flat (h : Layers p s) (hk : Flat k) (c : C) (i : I) :
    Flat (source k l p c i) := by
  unfold source
  by_cases hi : i = l
  · simp only [deposit, hi, if_true]
    exact loss_flat h hk c
  · simp only [deposit, hi, if_false]
    exact flat_const 0

theorem static_channels (s : ℝ) (k : Scalar) (p : Flow C E I) (ψ : Scalar)
    [Fintype C] :
    (link s k l p).growth ψ = p.growth ψ ∧
    (link s k l p).sumCurrent Bulk.Field.mass = p.sumCurrent Bulk.Field.mass := by
  refine ⟨?_,rfl⟩
  simp only [Flow.growth, Flow.term, Flow.sumCurrent, link, adjust, Bulk.Field.thermal,
    Bulk.Field.mass, Fin.cases_zero]

theorem compatible (s : ℝ) (k : Scalar) (h : Compatible p) : Compatible (link s k l p) :=
  ⟨h.columns,h.matrix⟩

/-- The unperturbed family has flat normal velocities. -/
def initial (q : Shock.Strength) (U Y Z : ℝ) (ψ : Scalar) (D u : ℝ) :=
  Active.family (Active.base q U Y Z) ψ U D u

variable (q : Shock.Strength) (U Y Z : ℝ) (ψ : Scalar) (D u : ℝ)

theorem layers_initial : Layers (initial q U Y Z ψ D u) (U-q.Q) := by
  constructor
  · intro c i
    rcases i with (⟨⟩|j) | j
    · let a := Shock.profile q Y Z
      let v := Shock.velocityScale q c
      change Flat (fun z => U-q.Q + v * a.a z)
      refine ⟨contDiff_const.add (contDiff_const.mul a.smooth), fun z t => ?_⟩
      rw [a.transverse (ray 1 z t) z (by simp +decide [ray, basis, Pi.single_apply])
        (by simp +decide [ray, basis, Pi.single_apply])]
    · exact flat_const (U-q.Q)
    · let a := Hidden.slope (Active.amp (Active.base q U Y Z) ψ u)
        (Active.amp (Active.base q U Y Z) ψ (D-u)) j
      change Flat (fun z => U + a * z 2)
      exact ⟨contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ (2 : Slot))),
        fun z t => by simp +decide [ray, basis, Pi.single_apply]⟩
  · intro y
    exact Impact.Atlas.level_face (Shock.plane (U-q.Q)) y

end Setup

section Weak

variable {I C E : Type*} [MeasurableSpace E] [Fintype I] [DecidableEq I]
    {s : ℝ} {k : Scalar} (l : I) {p : Flow C E I}

theorem point_eq (s : ℝ) (k : Scalar) (p : Flow C E I) (c : C) (x : X) (i : I) :
    (link s k l p).atPoint c x i =
    shifted s (load k p c i) (source k l p c i) (p.atPoint c x i) := by
  simp only [Flow.atPoint, link, shifted, action_add, load]
  rfl

theorem interior (a : Layers p s) (b : Flat k) (nn : ∀ x, 0 ≤ k x)
    (c : C) (x : X) (h : Interior p c x) : Interior (link s k l p) c x := by
  constructor
  · intro i
    rw [point_eq]
    exact shifted_laws _ _ _ _ (load_flat a b c i) (source_flat l a b c i)
      (a.axis c i) (h.laws i)
  · intro i
    change 0 ≤ (adjust s (load k p c i) (source k l p c i) (p.field c i)).viscous x
    rw [viscous_eq _ _ _ _ x (a.axis c i)]
    exact h.viscosity i
  · intro i j r
    simp only [link, Pi.add_apply, h.reaction i j r, pair_paired (k x) (speed p c x) i j r,
      neg_add]
  · intro i j
    let v := fun u => (p.field c u).v x
    change 0 ≤ workAt (p.transfer c x + pair (fun u => v u 0) (k x)) v i j
    rw [work_add]
    exact add_nonneg (h.dissipate i j) (mul_nonneg (nn x) (sq_nonneg _))
  · simp only [link, sum_add_distrib, h.energy, zero_add]
    exact (sum_add_distrib.symm.trans (supply_cancel (k x) l (speed p c x)))

theorem regular (a : Layers p s) (b : Flat k) (h : RegularCurrents p) :
    RegularCurrents (link s k l p) :=
  ⟨h.mass,
   fun i j c r => smooth_impulse _ _ _ _ j r (load_flat a b c i) (h.momentum i j c r),
   fun i c r => smooth_energy _ _ _ _ r (load_flat a b c i) (source_flat l a b c i)
     (a.axis c i) (h.energy i c r),
   fun i c r => smooth_thermal _ _ _ _ r (source_flat l a b c i) (h.thermal i c r),
   h.piola, h.evolution⟩

theorem face (a : Layers p s) (k : Scalar) (y : E) (i : I) :
    (link s k l p).face y i = p.face y i := by
  simp only [Flow.face, link, trace_eq _ _ _ _ _ _ (a.front y)]

theorem surface (a : Layers p s) (k : Scalar) :
    (link s k l p).press = p.press ∧ (link s k l p).shock = p.shock ∧
      (link s k l p).slip = p.slip := by
  refine ⟨?_, ?_, ?_⟩ <;> funext y <;> simp only [Flow.press, Flow.shock, Flow.slip, face l a k]

theorem visc (a : Layers p s) (k : Scalar) (d : Bool) :
    (link s k l p).visc d = p.visc d := by
  funext c z
  refine sum_congr rfl fun i _ => ?_
  change (if p.solid c i = d then
    (adjust s (load k p c i) (source k l p c i) (p.field c i)).viscous z else 0) = _
  rw [viscous_eq _ _ _ _ z (a.axis c i)]
  rfl

theorem drag (s : ℝ) (k : Scalar) (p : Flow C E I) :
    (link s k l p).drag = fun c x => p.drag c x + lossRate k p c x :=
  funext fun c => funext fun x =>
    drag_add (fun i => (p.field c i).v x) (p.transfer c x) (k x)

variable {φ : Scalar}

theorem finite (a : Layers p s) (b : Flat k) (t : Test p.geo.zone φ) (h : FiniteHeat p φ) :
    FiniteHeat (link s k l p) φ := by
  obtain ⟨p₁,p₂,p₃⟩ := surface l a k
  constructor
  · exact h.compression
  · rw [drag]
    intro c
    have f := t.product (loss_flat a b c).smooth
    have z := (f.smooth.continuous.integrable_of_hasCompactSupport
      (μ := volume) f.compact).restrict (s := p.geo.cell c)
    simp only [add_mul]
    exact (h.drag c).add'' z
  · intro d
    rw [visc l a]
    exact h.visc d
  · rw [p₁]
    exact h.press
  · rw [p₂]
    exact h.shock
  · rw [p₃]
    exact h.slip

variable [Fintype C]

theorem solution (a : Layers p s) (b : Flat k) (nn : ∀ x, 0 ≤ k x) (h : Solution p) :
    Solution (link s k l p) := by
  refine ⟨h.geometry,h.cover,regular l a b h.regular,?_,?_⟩
  · intro c
    exact (h.interior c).mono fun x hx => interior l a b nn c x hx
  · apply h.transmission.mono
    intro y hy i
    rw [face l a]
    exact hy i

theorem weak (a : Layers p s) (b : Flat k) (nn : ∀ x, 0 ≤ k x) (h : Admissible p φ) :
    Admissible (link s k l p) φ ∧ WeakSystem (link s k l p) φ := by
  have d : Admissible (link s k l p) φ :=
    ⟨solution l a b nn h.localLaws, compatible l s k h.traces, h.test, finite l a b h.test h.finite⟩
  exact ⟨d, weak_system d.localLaws d.traces d.test d.finite⟩

theorem drag_heat (a : Layers p s) (b : Flat k) (h : Admissible p φ) :
    p.geo.body φ (link s k l p).drag = p.geo.body φ p.drag + p.geo.body φ (lossRate k p) := by
  rw [drag]
  simp only [Geometry.body, add_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  have f := h.test.product (loss_flat a b c).smooth
  exact integral_add (h.finite.drag c) ((f.smooth.continuous.integrable_of_hasCompactSupport
    (μ := volume) f.compact).restrict (s := p.geo.cell c))

theorem heat (a : Layers p s) (b : Flat k) (h : Admissible p φ) (d : Readouts) :
    (link s k l p).reversible φ = p.reversible φ ∧
    ∀ j, (link s k l p).eight φ d j =
      p.eight φ d j + if j = 1 then p.geo.body φ (lossRate k p) else 0 := by
  obtain ⟨e,f,g⟩ := surface l a k
  constructor
  · rw [Flow.reversible, e]
    rfl
  intro j
  have g₀ : (link s k l p).geo = p.geo := rfl
  simp only [Flow.eight, f, g, visc l a, (static_channels l s k p φ).1, g₀, drag_heat l a b h]
  fin_cases j <;> simp +decide

end Weak

section Currents

variable {I C E : Type*} [MeasurableSpace E] [Fintype I] [DecidableEq I]
    (s : ℝ) (k : Scalar) (l : I) (p : Flow C E I)

theorem momentum_sum (a : Axis) :
    (link s k l p).sumCurrent (fun b => b.momentum a) =
    p.sumCurrent (fun b => b.momentum a) := by
  funext c r x
  simp only [Flow.sumCurrent, link, momentum_eq, sum_add_distrib]
  by_cases hr : r = 1
  · by_cases ha : a = 0 <;> simp [hr, axial, ha, ← mul_sum, load, force_cancel]
  · simp [hr]

theorem total_sum : (link s k l p).sumCurrent Bulk.Field.total =
    p.sumCurrent Bulk.Field.total := by
  funext c r x
  simp only [Flow.sumCurrent, link, total_eq, sum_add_distrib]
  by_cases hr : r = 1
  · simp only [if_pos hr, ← mul_sum]
    have t : (∑ i, ((p.field c i).v x 0 * load k p c i x + source k l p c i x)) = 0 :=
      supply_cancel (k x) l (speed p c x)
    rw [t, mul_zero, add_zero]
  · simp [hr]

theorem thermal_sum : (link s k l p).sumCurrent Bulk.Field.thermal = fun c r x =>
    p.sumCurrent Bulk.Field.thermal c r x +
      if r = 1 then Slide.distance s x * lossRate k p c x else 0 := by
  funext c r x
  simp only [Flow.sumCurrent, link, thermal_eq, sum_add_distrib]
  by_cases hr : r = 1 <;> simp [hr, ← mul_sum, source, deposit, lossRate]

variable {p} {q : Flow C E I}

theorem snapshot (m : p.snapshot = q.snapshot) (h : lossRate k p = lossRate k q) :
    (link s k l p).snapshot = (link s k l q).snapshot := by
  simp only [Flow.snapshot, Prod.mk.injEq] at m
  simp only [Flow.snapshot, Prod.mk.injEq, momentum_sum, total_sum, thermal_sum, h]
  have e := m.2.2.2.1
  rw [e]
  exact ⟨m.1,m.2.1,m.2.2.1,rfl,m.2.2.2.2⟩

/-- The force and supply values can change. The material data and even
the corrected heat fluxes are common to both solutions. -/
def Fixed (p q : Flow C E I) : Prop :=
  p.geo = q.geo ∧ p.phase = q.phase ∧ p.mode = q.mode ∧
  ∀ c i, (p.field c i).W = (q.field c i).W ∧ (p.field c i).ρ = (q.field c i).ρ ∧
    (p.field c i).pressure = (q.field c i).pressure ∧ (p.field c i).q = (q.field c i).q

theorem fixed (m : Matched p q) (h : lossRate k p = lossRate k q) :
    Fixed (link s k l p) (link s k l q) := by
  refine ⟨m.1, m.2.1, m.2.2.1, fun c i => ?_⟩
  obtain ⟨a,b,d,e⟩ := m.2.2.2.2.2 c i
  refine ⟨a,b,d,?_⟩
  have t : source k l p c i = source k l q c i := by
    funext x
    simp only [source, deposit]
    exact congrArg (fun r : ℝ => if i = l then r else 0) (congrFun (congrFun h c) x)
  simp only [link, adjust, t, e]

variable [Fintype C]

omit [DecidableEq I] in
theorem outflow (φ : Scalar) (m : p.snapshot = q.snapshot) (hg : p.geo = q.geo) :
    p.outflow φ = q.outflow φ := by
  have h : p.sumCurrent Bulk.Field.thermal = q.sumCurrent Bulk.Field.thermal :=
    congrArg (fun z => z.2.2.2.1) m
  simp only [Flow.outflow, Flow.term, h, hg]

end Currents

section Graph

variable {I C E : Type*} [MeasurableSpace E] [Fintype I] {p : Flow C E I}

/-- An edge records a strict gain in the dissipative pair work. -/
def Edge (p q : Flow C E I) (c : C) (x : X) (i j : I) : Prop :=
  workAt (p.transfer c x) (fun a => (p.field c a).v x) i j <
  workAt (q.transfer c x) (fun a => (q.field c a).v x) i j

def Connected (p q : Flow C E I) : Prop :=
  ∀ c x i j, Edge p q c x i j ∨ ∃ m, Edge p q c x i m ∧ Edge p q c x m j

variable {k : Scalar} (s : ℝ) [DecidableEq I] (l : I)

theorem edge (b : ∀ x, 0 < k x) {c : C} {x : X} {i j : I}
    (h : speed p c x i ≠ speed p c x j) : Edge p (link s k l p) c x i j := by
  let v := fun a => (p.field c a).v x
  change workAt (p.transfer c x) v i j <
    workAt (p.transfer c x + pair (fun a => v a 0) (k x)) v i j
  rw [work_add]
  exact lt_add_of_pos_right _ (mul_pos (b x) (sq_pos_of_ne_zero (sub_ne_zero.mpr h.symm)))

theorem connected (b : ∀ x, 0 < k x) (a d : I)
    (h : ∀ c x, speed p c x a ≠ speed p c x d) : Connected p (link s k l p) := by
  intro c x i j
  by_cases e : speed p c x i = speed p c x j
  · right
    by_cases f : speed p c x i = speed p c x a
    · exact ⟨d,edge s l b (f.symm ▸ h c x : speed p c x i ≠ speed p c x d),
        edge s l b (by rw [← e, f]; exact (h c x).symm)⟩
    · exact ⟨a,edge s l b f,edge s l b (by rw [← e]; exact Ne.symm f)⟩
  · exact .inl (edge s l b e)

variable [Fintype C] {φ : Scalar} {s}

omit [DecidableEq I] in
theorem detected (a : Layers p s) (b : Flat k) (t : Test p.geo.zone φ) (n : ∀ x, 0 ≤ φ x)
    (w : 0 < p.geo.window φ) (e : ∀ c x, 0 < lossRate k p c x) :
    0 < p.geo.body φ (lossRate k p) := by
  have hw : ∃ c ∈ (univ : Finset C), 0 < ∫ x in p.geo.cell c, φ x := by
    by_contra! h
    exact (not_le_of_gt w) (sum_nonpos h)
  obtain ⟨c,hc,u⟩ := hw
  refine sum_pos' (fun i _ => integral_nonneg fun x => mul_nonneg (e i x).le (n x))
    ⟨c,hc,?_⟩
  have r := t.product (loss_flat a b c).smooth
  have j := (r.smooth.continuous.integrable_of_hasCompactSupport
    (μ := volume) r.compact).restrict (s := p.geo.cell c)
  have g := (t.smooth.continuous.integrable_of_hasCompactSupport
    (μ := volume) t.compact).restrict (s := p.geo.cell c)
  refine (integral_pos_iff_support_of_nonneg
    (fun x => mul_nonneg (e c x).le (n x)) j).mpr ?_
  exact lt_of_lt_of_le ((integral_pos_iff_support_of_nonneg n g).mp u)
    (measure_mono fun x hx => mul_ne_zero (e c x).ne' hx)

end Graph

section Family

open Set

theorem moments (b c U : ℝ) (x : X) :
    (∑ i, (Hidden.mix b c U i).v x 0) = 8*U ∧
    (∑ i, ((Hidden.mix b c U i).v x 0)^2) = 8*U^2 + 4*(b^2+c^2)*(x 2)^2 := by
  simp +decide [Hidden.mix, Shear.field, Hidden.slope, Fintype.sum_prod_type,
    Fin.sum_univ_four, Fintype.sum_bool]
  constructor <;> ring

theorem common {C E I : Type*} [MeasurableSpace E] [Fintype I] (p : Flow C E I)
    (k : Scalar) (U : ℝ) {a b c d : ℝ} (h : a^2+b^2=c^2+d^2) :
    lossRate k (p.overlay a b U) = lossRate k (p.overlay c d U) := by
  funext i x
  simp only [lossRate, power_eq, speed, Flow.overlay, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, (moments a b U x).1, (moments a b U x).2,
    (moments c d U x).1, (moments c d U x).2, h]

abbrev Species := (Unit ⊕ Bool) ⊕ Hidden.I
def gas : Species := .inl (.inl ())
def receiver : Species := .inl (.inr true)

variable (q : Shock.Strength) (M Y Z : ℝ) (φ : Scalar) (D u : ℝ) (k : Scalar)

def linked := link (M-q.Q) k receiver (initial q M Y Z φ D u)

theorem separated (c : Bool) (x : X) :
    let p := initial q M Y Z φ D u
    speed p c x gas ≠ speed p c x receiver := by
  change M-q.Q + Shock.velocityScale q c * (Shock.profile q Y Z).a x ≠ M-q.Q
  have h : 0 < Shock.velocityScale q c := by
    cases c
    · exact q.Q_pos
    · exact div_pos q.Q_pos q.R_pos
  exact (lt_add_of_pos_right _ (mul_pos h ((Shock.profile q Y Z).pos x))).ne'

variable {k}

theorem active (b : ∀ x, 0 < k x) :
    let p := initial q M Y Z φ D u
    Connected p (linked q M Y Z φ D u k) ∧ ∀ c x, 0 < lossRate k p c x :=
  ⟨connected _ _ b gas receiver (separated q M Y Z φ D u),
    fun c x => power_pos _ _ (b x) gas receiver (separated q M Y Z φ D u c x)⟩

theorem event (t : ℝ) (hM : 0 ≤ M) (k : Scalar) :
    let a := linked q M Y Z φ D u k
    let x := Shock.event q M t
    let f := a.field false gas
    Shock.mach f (a.entropy false gas) x = M ∧
    (f.v x 0 - (M-q.Q)) / Shock.sound (f.ρ x) (a.entropy false gas x) = q.Q ∧
    Shock.curl f x = ![0,Y,Z] ∧ Shock.curl (a.field true gas) x = ![0,Y/q.R,Z/q.R] ∧
    a.shock (Shock.axis t) = q.loss := by
  obtain ⟨a,b,c,d,e⟩ := Shock.prescribed q M Y Z t hM
  refine ⟨a,b,c,d,?_⟩
  change (link _ k receiver (initial q M Y Z φ D u)).shock (Shock.axis t) = _
  rw [(surface receiver (layers_initial q M Y Z φ D u) k).2.1]
  unfold initial Active.family
  rw [(overlay_sheets _ _ _ _).2.1, (Active.channels q M Y Z).1]
  exact e

theorem receiver_flux (b : ∀ x, 0 < k x) (c : Bool) (x : X)
    (hx : x ∈ (initial q M Y Z φ D u).geo.cell c) :
    let p := initial q M Y Z φ D u
    let f := (linked q M Y Z φ D u k).field c receiver
    let K := 1 + 2 * |Slide.distance (M-q.Q) x| * lossRate k p c x
    0 < K ∧ ∀ j : Axis, f.q x j = -K * dx j.succ f.e x := by
  have pos := (active q M Y Z φ D u b).2 c x
  dsimp only
  refine ⟨by positivity, fun j => ?_⟩
  let s := M-q.Q
  let p := initial q M Y Z φ D u
  change 0 < Slide.sign c * Slide.distance s x at hx
  change (Slide.field s c true).q x j + (if j = 0 then Slide.distance s x *
    source k receiver p c receiver x else 0) =
      -(1 + 2 * |Slide.distance s x| * lossRate k p c x) *
        dx j.succ (Slide.field s c true).e x
  have hh : source k receiver p c receiver x = lossRate k p c x := by
    simp [source, deposit, lossRate]
  rw [hh, Slide.energy_rate]
  fin_cases j <;> simp +decide [Slide.field, basis, Pi.single_apply]
  cases c
  · simp only [Slide.sign, Bool.false_eq_true, if_false, neg_one_mul, neg_pos] at hx
    rw [abs_of_neg hx]
    simp [Slide.offset, Slide.sign]
    ring
  · simp only [Slide.sign, if_true, one_mul] at hx
    rw [abs_of_pos hx]
    simp [Slide.offset, Slide.sign]
    ring

end Family

section Result

open Set

variable (q : Shock.Strength) (M Y Z : ℝ) {φ k : Scalar} {D : ℝ}

theorem ledger (h : Admissible (Active.base q M Y Z) φ)
    (w : 0 < (Active.base q M Y Z).geo.window φ) (b : Flat k) (d : Readouts)
    (u : ℝ) (hu : u ∈ Icc 0 D) :
    let a := linked q M Y Z φ D u k
    let f := initial q M Y Z φ D u
    a.eight φ d 2 = 2*f.geo.window φ + u ∧
    a.eight φ d 3 = 2*D-u ∧
    a.reversible φ = f.reversible φ ∧
    ∀ j, a.eight φ d j = f.eight φ d j + if j = 1 then f.geo.body φ (lossRate k f) else 0 := by
  let p := Active.base q M Y Z
  let f := initial q M Y Z φ D u
  let a := linked q M Y Z φ D u k
  obtain ⟨u₂,u₃⟩ := Active.allocation p M h w d u hu
  have adm : Admissible f φ := admissible_overlay h _ _ _
  obtain ⟨r,e⟩ := heat receiver (layers_initial q M Y Z φ D u) b adm d
  have fv := (Active.channels q M Y Z).2.2.2
  have p₂ : p.eight φ d 2 = 2*p.geo.window φ := by
    change p.geo.body φ (p.visc false) = _
    rw [fv false]
    exact Slide.fluid_heat _
  have p₃ : p.eight φ d 3 = 0 := by
    change p.geo.body φ (p.visc true) = _
    rw [fv true]
    exact Slide.solid_heat _
  refine ⟨(e 2).trans ?_, (e 3).trans ?_, r, e⟩
  · rw [if_neg (by decide), add_zero]
    exact u₂.trans (by rw [p₂]; rfl)
  · rw [if_neg (by decide), add_zero]
    exact u₃.trans (by rw [p₃, zero_add])

theorem equal_data (h : Admissible (Active.base q M Y Z) φ)
    (w : 0 < (Active.base q M Y Z).geo.window φ) (b : Flat k) (d : Readouts)
    (u v : ℝ) (hu : u ∈ Icc 0 D) (hv : v ∈ Icc 0 D) :
    let a := linked q M Y Z φ D u k
    let r := linked q M Y Z φ D v k
    Fixed a r ∧ a.snapshot = r.snapshot ∧ a.reversible φ = r.reversible φ ∧
      a.outflow φ = r.outflow φ ∧
      ∀ i, i ≠ 2 → i ≠ 3 → a.eight φ d i = r.eight φ d i := by
  let p := Active.base q M Y Z
  have eq : lossRate k (initial q M Y Z φ D u) = lossRate k (initial q M Y Z φ D v) :=
    common p k M ((Active.level p w u hu).trans (Active.level p w v hv).symm)
  obtain ⟨m,c,r,_,e⟩ := Active.indistinguishable p M w d u v hu hv
  have fx := fixed (M-q.Q) k receiver m eq
  have sm := snapshot (M-q.Q) k receiver c eq
  obtain ⟨_,_,r₁,j⟩ := ledger q M Y Z h w b d u hu
  obtain ⟨_,_,r₂,l⟩ := ledger q M Y Z h w b d v hv
  refine ⟨fx,sm,r₁.trans (r.trans r₂.symm),outflow φ sm fx.1, fun i h₂ h₃ => ?_⟩
  refine (j i).trans (Eq.trans ?_ (l i).symm)
  rw [eq]
  exact congrArg (· + _) (e i h₂ h₃)

theorem continuum (b : Flat k) (bk : ∀ x, 0 < k x) (t : ℝ) (ht : 0 < t)
    (hD : 0 < D) (d : Readouts) :
    let g := Active.base q M Y Z
    ∃ ψ, Admissible g ψ ∧ (∀ x, 0 ≤ ψ x) ∧ tsupport ψ ⊆ Active.region q M ∧
      ψ (Shock.event q M t) = 1 ∧ 0 < g.geo.window ψ ∧ ∀ u ∈ Icc 0 D,
      let a := linked q M Y Z ψ D u k
      let f := initial q M Y Z ψ D u
      Admissible a ψ ∧ WeakSystem a ψ ∧ Connected f a ∧
      (∀ i, physical i → 0 < a.eight ψ d i) ∧ f.eight ψ d 1 < a.eight ψ d 1 ∧
      a.eight ψ d 2 = 2*g.geo.window ψ + u ∧ a.eight ψ d 3 = 2*D-u ∧
      (∑ i, a.eight ψ d i) = d.stopped + a.outflow ψ - a.reversible ψ ∧
      ∀ v ∈ Icc 0 D, let r := linked q M Y Z ψ D v k
      Fixed a r ∧ a.snapshot = r.snapshot ∧ a.reversible ψ = r.reversible ψ ∧
      a.outflow ψ = r.outflow ψ ∧
      ∀ i, i ≠ 2 → i ≠ 3 → a.eight ψ d i = r.eight ψ d i := by
  obtain ⟨ψ,h,n,s,e,w,l⟩ := Active.sample q M Y Z t ht
  refine ⟨ψ,h,n,s,e,w,fun u hu => ?_⟩
  let f := initial q M Y Z ψ D u
  obtain ⟨adm,_,r,_⟩ := Active.realized _ M h n w l hD d u hu
  have a := layers_initial q M Y Z ψ D u
  obtain ⟨valid,sys⟩ := weak receiver a b (fun x => (bk x).le) adm
  obtain ⟨conn,pow⟩ := active q M Y Z ψ D u bk
  have j : 0 < f.geo.body ψ (lossRate k f) := detected a b adm.test n w pow
  obtain ⟨fluid,solid,_,z⟩ := ledger q M Y Z h w b d u hu
  refine ⟨valid,sys,conn,?_,?_,fluid,solid,eight_balance valid.localLaws valid.test valid.finite d,
    fun v hv => equal_data q M Y Z h w b d u v hu hv⟩
  · intro i hi
    rw [z i]
    exact add_pos_of_pos_of_nonneg (r i hi) (ite_nonneg j.le le_rfl)
  · rw [z 1, if_pos rfl]
    exact lt_add_of_pos_right _ j

end Result

section Recovery

open Set

/-! A report can contain the exact aggregate currents, noisy side
measurements, or any other information admitted by the relation. -/
variable {O : Type*} {D : ℝ} (A : O → ℝ → Prop) (B : ℝ)

def Fits (D : ℝ) (F : ℝ → Fin 8 → ℝ) : Prop :=
  ∃ g : O → Fin 8 → ℝ, ∀ y u, u ∈ Icc 0 D → A y u → ∀ i, |g y i - F u i| ≤ B

def ReturnsMember (D : ℝ) (F : ℝ → Fin 8 → ℝ) : Prop :=
  ∃ z : O → ℝ, (∀ y, z y ∈ Icc 0 D) ∧
    ∀ y u, u ∈ Icc 0 D → A y u → ∀ i, |F (z y) i - F u i| ≤ B

def Diameter (D : ℝ) : Prop :=
  ∀ y u v, u ∈ Icc 0 D → v ∈ Icc 0 D → A y u → A y v → |u-v| ≤ 2*B

theorem criterion (hd : 0 ≤ D) (F : ℝ → Fin 8 → ℝ)
    (iso : ∀ u v, u ∈ Icc 0 D → v ∈ Icc 0 D →
      |F u 2 - F v 2| = |u-v| ∧ ∀ i, |F u i - F v i| ≤ |u-v|) :
    (Fits A B D F ↔ Diameter A B D) ∧ (ReturnsMember A B D F ↔ Diameter A B D) := by
  have necessary : Fits A B D F → Diameter A B D := by
    rintro ⟨g,h⟩ y u v hu hv a b
    rw [← (iso u v hu hv).1, abs_le]
    have m := abs_le.mp (h y u hu a 2)
    have n := abs_le.mp (h y v hv b 2)
    constructor <;> linarith only [m.1,m.2,n.1,n.2]
  have enough : Diameter A B D → ReturnsMember A B D F := by
    intro h
    let S := fun y => {u | u ∈ Icc 0 D ∧ A y u}
    let z := fun y => min D (max 0 (sSup (S y)-B))
    have hz (y : O) : z y ∈ Icc 0 D :=
      ⟨le_min hd (le_max_left _ _), min_le_left _ _⟩
    refine ⟨z,hz,fun y u hu a i => ((iso _ _ (hz y) hu).2 i).trans ?_⟩
    have hu' : u ∈ S y := ⟨hu,a⟩
    have low : u ≤ sSup (S y) := le_csSup ⟨D,fun _ r => r.1.2⟩ hu'
    have high : sSup (S y) ≤ u + 2*B := by
      apply csSup_le ⟨u,hu'⟩
      intro v hv
      linarith only [(abs_le.mp (h y v u hv.1 hu hv.2 a)).2]
    have hb : 0 ≤ B := by linarith only [low,high]
    rw [abs_le]
    constructor
    · have e : u-B ≤ z y :=
        le_min ((sub_le_self u hb).trans hu.2) (le_max_of_le_right (sub_le_sub_right low _))
      linarith only [e]
    · have e : z y ≤ u+B :=
        min_le_of_right_le (max_le (add_nonneg hu.1 hb) (by linarith only [high]))
      linarith only [e]
  have forget : ReturnsMember A B D F → Fits A B D F := by
    rintro ⟨z,_,h⟩
    exact ⟨fun y => F (z y), h⟩
  exact ⟨⟨necessary,forget ∘ enough⟩,⟨necessary ∘ forget,enough⟩⟩

variable (q : Shock.Strength) (M Y Z : ℝ) {φ k : Scalar}

def target (φ k : Scalar) (D : ℝ) (d : Readouts) (u : ℝ) :=
  (linked q M Y Z φ D u k).eight φ d

theorem recovery (h : Admissible (Active.base q M Y Z) φ)
    (w : 0 < (Active.base q M Y Z).geo.window φ) (b : Flat k) (d : Readouts) (hd : 0 ≤ D) :
    let F := target q M Y Z φ k D d
    (Fits A B D F ↔ Diameter A B D) ∧ (ReturnsMember A B D F ↔ Diameter A B D) := by
  apply criterion A B hd
  intro u v hu hv
  obtain ⟨a,c,_⟩ := ledger q M Y Z h w b d u hu
  obtain ⟨e,f,_⟩ := ledger q M Y Z h w b d v hv
  unfold target
  have m : |(linked q M Y Z φ D u k).eight φ d 2 -
      (linked q M Y Z φ D v k).eight φ d 2| = |u-v| := by
    rw [a,e]
    exact congrArg abs (add_sub_add_left_eq_sub _ _ _)
  refine ⟨m,fun i => ?_⟩
  by_cases i₂ : i = 2
  · subst i
    exact m.le
  by_cases i₃ : i = 3
  · rw [i₃,c,f,sub_sub_sub_cancel_left,abs_sub_comm]
  rw [(equal_data q M Y Z h w b d u v hu hv).2.2.2.2 i i₂ i₃, sub_self, abs_zero]
  exact abs_nonneg _

theorem aggregate (h : Admissible (Active.base q M Y Z) φ)
    (w : 0 < (Active.base q M Y Z).geo.window φ) (b : Flat k) (d : Readouts) (hd : 0 ≤ D) :
    (∃ g : Fin 8 → ℝ, ∀ u ∈ Icc 0 D, ∀ i, |g i - target q M Y Z φ k D d u i| ≤ B) ↔
      D/2 ≤ B := by
  have a := (recovery (fun (_ : Unit) _ => True) B q M Y Z h w b d hd).1
  constructor
  · rintro ⟨g,j⟩
    have r := a.mp ⟨fun _ => g,fun _ u hu _ => j u hu⟩ () D 0 ⟨hd,le_rfl⟩ ⟨le_rfl,hd⟩
      trivial trivial
    rw [sub_zero, abs_of_nonneg hd] at r
    linarith only [r]
  · intro r
    obtain ⟨g,j⟩ := a.mpr (fun _ u v hu hv _ _ => abs_le.mpr (by
      constructor <;> linarith only [r,hu.1,hu.2,hv.1,hv.2]))
    exact ⟨g (),fun u hu => j () u hu trivial⟩

end Recovery

section Probe

open Set

variable (q : Shock.Strength) (M Y Z : ℝ) {φ k : Scalar} {D : ℝ}

theorem reading (w : 0 < (Active.base q M Y Z).geo.window φ)
    (x : X) (u : ℝ) (hu : u ∈ Icc 0 D) (k : Scalar) :
    Active.sensor x (linked q M Y Z φ D u k) =
      2 + x 0 / (Active.base q M Y Z).geo.window φ * u :=
  Active.reading _ M w u x hu

theorem probe (h : Admissible (Active.base q M Y Z) φ)
    (w : 0 < (Active.base q M Y Z).geo.window φ) (b : Flat k) (d : Readouts) (hd : 0 ≤ D)
    (x : X) (ht : 0 < x 0) {ε : ℝ} (he : 0 ≤ ε) (B : ℝ) :
    let A := fun y u => |y - Active.sensor x (linked q M Y Z φ D u k)| ≤ ε
    let R := min (D/2) (ε / (x 0 / (Active.base q M Y Z).geo.window φ))
    let F := target q M Y Z φ k D d
    (Fits A B D F ↔ R ≤ B) ∧ (ReturnsMember A B D F ↔ R ≤ B) := by
  let A := fun y u => |y - Active.sensor x (linked q M Y Z φ D u k)| ≤ ε
  let g := x 0 / (Active.base q M Y Z).geo.window φ
  let R := min (D/2) (ε/g)
  have gp : 0 < g := div_pos ht w
  have eq : Diameter A B D ↔ R ≤ B := by
    constructor
    · intro l
      have r : 0 ≤ R := le_min (by positivity) (by positivity)
      have a : 2*R ∈ Icc 0 D :=
        ⟨by positivity,by linarith only [show R ≤ D/2 from min_le_left _ _]⟩
      have z : (0 : ℝ) ∈ Icc 0 D := ⟨le_rfl,hd⟩
      have f : 0 ≤ g*R := mul_nonneg gp.le r
      have m : g*R ≤ ε := by
        rw [mul_comm, ← le_div_iff₀ gp]
        exact min_le_right _ _
      have e (u : ℝ) (hu : u ∈ Icc 0 D) (t : u = 0 ∨ u = 2*R) : A (2+g*R) u := by
        unfold A
        rw [reading q M Y Z w x u hu, abs_le]
        change -ε ≤ 2+g*R - (2+g*u) ∧ 2+g*R - (2+g*u) ≤ ε
        rcases t with rfl|rfl <;> constructor <;> linarith only [f,m]
      have t := l _ _ _ a z (e _ a (.inr rfl)) (e _ z (.inl rfl))
      linarith only [(abs_le.mp t).2]
    · intro hb y u v hu hv a e
      unfold A at a e
      rw [reading q M Y Z w x u hu] at a
      rw [reading q M Y Z w x v hv] at e
      have l : |u-v| / 2 ≤ R := by
        apply le_min
        · have z : |u-v| ≤ D := abs_le.mpr (by
            constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2])
          exact div_le_div_of_nonneg_right z zero_le_two
        · change |y - (2 + g*u)| ≤ ε at a
          change |y - (2 + g*v)| ≤ ε at e
          rw [le_div_iff₀ gp, div_mul_eq_mul_div, div_le_iff₀ zero_lt_two,
            ← abs_of_pos gp, ← abs_mul, abs_le]
          constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,
            (abs_le.mp e).1,(abs_le.mp e).2]
      linarith only [l,hb]
  have r := recovery A B q M Y Z h w b d hd
  exact ⟨r.1.trans eq,r.2.trans eq⟩

end Probe

end Kasumi.General.Axial
#print axioms Kasumi.General.Axial.pair_paired
#print axioms Kasumi.General.Axial.network_action
#print axioms Kasumi.General.Axial.action_add
#print axioms Kasumi.General.Axial.work_add
#print axioms Kasumi.General.Axial.force_cancel
#print axioms Kasumi.General.Axial.supply_cancel
#print axioms Kasumi.General.Axial.network_squares
#print axioms Kasumi.General.Axial.drag_add
#print axioms Kasumi.General.Axial.power_nonneg
#print axioms Kasumi.General.Axial.power_eq
#print axioms Kasumi.General.Axial.power_pos
#print axioms Kasumi.General.Axial.momentum_eq
#print axioms Kasumi.General.Axial.thermal_eq
#print axioms Kasumi.General.Axial.total_eq
#print axioms Kasumi.General.Axial.trace_eq
#print axioms Kasumi.General.Axial.viscous_eq
#print axioms Kasumi.General.Axial.field_axial
#print axioms Kasumi.General.Axial.field_power
#print axioms Kasumi.General.Axial.field_smooth
#print axioms Kasumi.General.Axial.smooth_impulse
#print axioms Kasumi.General.Axial.smooth_thermal
#print axioms Kasumi.General.Axial.smooth_energy
#print axioms Kasumi.General.Axial.field_diff
#print axioms Kasumi.General.Axial.field_div
#print axioms Kasumi.General.Axial.shifted_laws
#print axioms Kasumi.General.Axial.flat_sub
#print axioms Kasumi.General.Axial.flat_mul
#print axioms Kasumi.General.Axial.flat_const
#print axioms Kasumi.General.Axial.flat_sum
#print axioms Kasumi.General.Axial.load_flat
#print axioms Kasumi.General.Axial.loss_flat
#print axioms Kasumi.General.Axial.source_flat
#print axioms Kasumi.General.Axial.static_channels
#print axioms Kasumi.General.Axial.compatible
#print axioms Kasumi.General.Axial.layers_initial
#print axioms Kasumi.General.Axial.point_eq
#print axioms Kasumi.General.Axial.interior
#print axioms Kasumi.General.Axial.regular
#print axioms Kasumi.General.Axial.face
#print axioms Kasumi.General.Axial.surface
#print axioms Kasumi.General.Axial.visc
#print axioms Kasumi.General.Axial.drag
#print axioms Kasumi.General.Axial.finite
#print axioms Kasumi.General.Axial.solution
#print axioms Kasumi.General.Axial.weak
#print axioms Kasumi.General.Axial.drag_heat
#print axioms Kasumi.General.Axial.heat
#print axioms Kasumi.General.Axial.momentum_sum
#print axioms Kasumi.General.Axial.total_sum
#print axioms Kasumi.General.Axial.thermal_sum
#print axioms Kasumi.General.Axial.snapshot
#print axioms Kasumi.General.Axial.fixed
#print axioms Kasumi.General.Axial.outflow
#print axioms Kasumi.General.Axial.edge
#print axioms Kasumi.General.Axial.connected
#print axioms Kasumi.General.Axial.detected
#print axioms Kasumi.General.Axial.moments
#print axioms Kasumi.General.Axial.common
#print axioms Kasumi.General.Axial.separated
#print axioms Kasumi.General.Axial.active
#print axioms Kasumi.General.Axial.event
#print axioms Kasumi.General.Axial.receiver_flux
#print axioms Kasumi.General.Axial.ledger
#print axioms Kasumi.General.Axial.equal_data
#print axioms Kasumi.General.Axial.continuum
#print axioms Kasumi.General.Axial.criterion
#print axioms Kasumi.General.Axial.recovery
#print axioms Kasumi.General.Axial.aggregate
#print axioms Kasumi.General.Axial.reading
#print axioms Kasumi.General.Axial.probe
