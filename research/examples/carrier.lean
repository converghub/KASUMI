import GeneralObstruction
import GeneralBulkBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Exchange of internal energy between two co-moving constituents on an
arbitrary piecewise-regular background. A unit of energy is first added
to the hot constituent. The transfer can subsequently depend on the
state. No other constituent, surface, force, or work law is modified.
-/

noncomputable section
namespace Kasumi.Carrier
open Coupled General MeasureTheory Finset

variable {C E I : Type*} [MeasurableSpace E]

section Base

/-- The two members may have different phases, elastic potentials,
stresses, and forces. Both pass continuously through every sheet. -/
structure Pair (p : Flow C E I) (l h : I) (b U : ℝ) : Prop where
  apart : l ≠ h
  rho : ∀ c i, i=l ∨ i=h → ∀ x, (p.field c i).ρ x = 1
  vel : ∀ c i, i=l ∨ i=h → ∀ x j, (p.field c i).v x j = if j=0 then U+b*x 2 else 0
  energy : ∀ c i, i=l ∨ i=h → ∀ x, (p.field c i).e x = 1+b^2*x 0
  mode : ∀ z i, i=l ∨ i=h → p.mode z i = .through

def rate (b U : ℝ) (w : Scalar) (x : X) := dx 0 w x + (U+b*x 2)*dx 1 w x

def addE (d : Scalar) (f : Bulk.Field) : Bulk.Field :=
  {f with e := fun x => f.e x + d x}

variable [DecidableEq I]

def increment (l h : I) (w : Scalar) (i : I) (x : X) :=
  (if i = l then w x else 0) + (if i = h then 1 - w x else 0)

def supply (l h : I) (r : Scalar) (i : I) (x : X) :=
  (if i = l then r x else 0) - (if i = h then r x else 0)

def shift (p : Flow C E I) (l h : I) (w r : Scalar) : Flow C E I :=
  {p with
    field := fun c i => addE (increment l h w i) (p.field c i)
    entropy := fun c i x => if i = l ∨ i = h then
      Real.log ((p.field c i).e x + increment l h w i x) else p.entropy c i x
    input := fun c x i => p.input c x i + supply l h r i x}

variable {p : Flow C E I} {l h i : I} {b U : ℝ} {w r : Scalar}

theorem cold (d : Pair p l h b U) (w r : Scalar) (c : C) (x : X) :
    ((shift p l h w r).field c l).e x = 1+b^2*x 0+w x ∧
    (shift p l h w r).input c x l = p.input c x l+r x ∧
    (shift p l h w r).entropy c l x = Real.log (1+b^2*x 0+w x) := by
  simp [shift, addE, increment, supply, d.apart, d.energy c l (.inl rfl) x]

theorem hot (d : Pair p l h b U) (w r : Scalar) (c : C) (x : X) :
    ((shift p l h w r).field c h).e x = 1+b^2*x 0+(1-w x) ∧
    (shift p l h w r).input c x h = p.input c x h-r x ∧
    (shift p l h w r).entropy c h x = Real.log (1+b^2*x 0+(1-w x)) := by
  simp [shift, addE, increment, supply, d.apart.symm, d.energy c h (.inr rfl) x, sub_eq_add_neg]

theorem unchanged (p : Flow C E I) (w r : Scalar) (c : C) (hl : i ≠ l) (hh : i ≠ h) :
    (shift p l h w r).field c i = p.field c i ∧
    (shift p l h w r).entropy c i = p.entropy c i ∧
    ∀ x, (shift p l h w r).input c x i = p.input c x i := by
  simp [shift, addE, increment, supply, hl, hh]

/-- Includes all local values of the two traces, deformation, energy input,
and reaction network, even if the two explicit functions differ elsewhere. -/
theorem coincide (p : Flow C E I) (l h : I) {w r v t : Scalar} {x : X}
    (hw : w x = v x) (hr : r x = t x) (c : C) (i : I) :
    let a := shift p l h w r
    let z := shift p l h v t
    traceAt (a.field c i) x (a.entropy c i x) = traceAt (z.field c i) x (z.entropy c i x) ∧
    (a.field c i).F x = (z.field c i).F x ∧ (a.field c i).pressure x = (z.field c i).pressure x ∧
    (a.field c i).τ x = (z.field c i).τ x ∧ a.input c x = z.input c x ∧ a.transfer c x = z.transfer c x := by
  dsimp only
  refine ⟨?_,rfl,rfl,rfl,?_,rfl⟩
  · simp only [traceAt,shift,addE,increment,hw]
    rfl
  · funext j
    simp only [shift,supply,hr]

theorem increment_c1 (l h i : I) (hw : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (increment l h w i) := by
  unfold increment
  apply ContDiff.add
  · by_cases hl : i=l
    · simp only [if_pos hl]
      exact hw
    simp only [if_neg hl]
    exact contDiff_const
  · by_cases hh : i=h
    · simp only [if_pos hh]
      exact contDiff_const.sub hw
    simp only [if_neg hh]
    exact contDiff_const

theorem supply_sum [Fintype I] (l h : I) (r : Scalar) (x : X) :
    (∑ i, supply l h r i x) = 0 := by
  simp [supply,sum_sub_distrib]

theorem exchange_sum [Fintype I] (p : Flow C E I) (l h : I) (w r : Scalar) (c : C) (x : X) :
    (∑ i, (shift p l h w r).input c x i) = ∑ i, p.input c x i := by
  simp only [shift,sum_add_distrib,supply_sum,add_zero]

end Base

section Field

section Field
variable {f : Bulk.Field} {u : Scalar} {x : X}

theorem thermal_eq (f : Bulk.Field) (u : Scalar) (k : Slot) :
    (addE u f).thermal k = fun y => f.thermal k y + f.mass k y * u y := by
  funext y
  change f.mass k y * (f.e y + u y) + Fin.cases 0 (f.q y) k = _
  rw [Bulk.Field.thermal]
  ring

theorem total_eq (f : Bulk.Field) (u : Scalar) (k : Slot) :
    (addE u f).total k = fun y => f.total k y + f.mass k y * u y := by
  funext y
  change (addE u f).thermal k y + f.mass k y * (f.W (f.F y) - f.kinetic y) +
    (∑ i, f.momentum i k y * f.v y i) = _
  rw [thermal_eq, Bulk.Field.total]
  ring

theorem regular_field (hf : f.Regular x) (hu : ContDiff ℝ 1 u) :
    (addE u f).Regular x := by
  refine ⟨hf.potential, hf.velocity, hf.deform, hf.m, hf.p, fun k => ?_⟩
  rw [thermal_eq]
  exact (hf.u k).add ((hf.m k).mul (hu.differentiable le_rfl x))

theorem total_increment (hf : f.Regular x) (hu : ContDiff ℝ 1 u)
    (hm : divergence f.mass x = 0) :
    divergence (addE u f).total x =
      divergence f.total x + ∑ k, f.mass k x * dx k u x := by
  have d (k : Slot) : dx k ((addE u f).total k) x = dx k (f.total k) x +
      dx k (f.mass k) x * u x + f.mass k x * dx k u x := by
    have a := (along (Bulk.Field.total_diff hf k) k).add
      ((along (hf.m k) k).mul (along (hu.differentiable le_rfl x) k))
    have b := along (Bulk.Field.total_diff (regular_field hf hu) k) k
    rw [total_eq] at b ⊢
    simpa only [ray_zero, add_assoc] using b.unique a
  unfold divergence at *
  simp only [d, sum_add_distrib, ← sum_mul, hm,zero_mul,add_zero]

theorem rate_neg (b U : ℝ) (hu : ContDiff ℝ 1 u) (x : X) :
    rate b U (fun y => 1-u y) x = -rate b U u x := by
  have s (k : Slot) : dx k (fun y => 1 - u y) x = -dx k u x := by
    have h := along ((hu.differentiable le_rfl x).const_sub 1) k
    have t := (along (hu.differentiable le_rfl x) k).const_sub 1
    exact h.unique t
  rw [rate,rate,s,s,mul_neg,neg_add]

end Field

variable {p : Flow C E I} {l h i : I} {b U : ℝ} {w r : Scalar}

/-- Common mass flux of both selected constituents. -/
def stream (b U : ℝ) : Current := fun k x =>
  Fin.cases 1 (fun j => if j=0 then U+b*x 2 else 0) k

theorem stream_eq (d : Pair p l h b U) (c : C) (hi : i=l ∨ i=h) :
    (p.field c i).mass = stream b U := by
  funext k x
  rw [Bulk.Field.mass,d.rho c i hi x,one_mul,show (p.field c i).v x = _ from funext (d.vel c i hi x)]
  rfl

theorem stream_product (b U : ℝ) (u : Scalar) (x : X) :
    (∑ k, stream b U k x * dx k u x) = rate b U u x := by
  rw [Fin.sum_univ_succ]
  simp only [stream,Fin.cases_zero,Fin.cases_succ]
  rw [Fin.sum_univ_three]
  simp +decide [rate]

variable [DecidableEq I]

theorem carry_rate (d : Pair p l h b U) (c : C) (i : I) (hw : ContDiff ℝ 1 w) (x : X) :
    (∑ k, (p.field c i).mass k x * dx k (increment l h w i) x) =
      supply l h (rate b U w) i x := by
  by_cases hl : i=l
  · subst i
    rw [stream_eq d c (.inl rfl),stream_product]
    unfold increment
    simp [supply,d.apart]
  by_cases hh : i=h
  · subst i
    rw [stream_eq d c (.inr rfl),stream_product]
    unfold increment
    simp [supply,d.apart.symm,rate_neg b U hw]
  unfold increment
  simp [supply,hl,hh,dx]

theorem regular (l h : I) (hw : ContDiff ℝ 1 w) (r : Scalar) (hp : RegularCurrents p) :
    RegularCurrents (shift p l h w r) := by
  refine ⟨hp.mass,hp.momentum,?_,?_,hp.piola,hp.evolution⟩
  · intro i c k
    change ContDiff ℝ 1 ((addE (increment l h w i) (p.field c i)).total k)
    rw [total_eq]
    exact (hp.energy i c k).add ((hp.mass i c k).mul (increment_c1 l h i hw))
  · intro i c k
    change ContDiff ℝ 1 ((addE (increment l h w i) (p.field c i)).thermal k)
    rw [thermal_eq]
    exact (hp.thermal i c k).add ((hp.mass i c k).mul (increment_c1 l h i hw))

end Field

section Interior

variable [DecidableEq I] {p : Flow C E I} {l h i : I} {b U : ℝ} {w r : Scalar}
  {c : C} {x : X} {z : E}

variable [Fintype I]

/-- The 17-row balance block changes in exactly two energy rows. -/
theorem balance_rows (d : Pair p l h b U) (hw : ContDiff ℝ 1 w)
    (r : Scalar) (hp : Interior p c x) (i : I) :
    let a := shift p l h w r
    let g := a.field c i
    (a.atPoint c x i).Regular ∧ 0 < g.ρ x ∧
    divergence g.mass x = 0 ∧
    (∀ j, divergence (g.momentum j) x = actionAt (a.transfer c x) i j) ∧
    divergence g.total x - a.input c x i =
      supply l h (fun y => rate b U w y - r y) i x ∧
    (∀ j, divergence (g.column j) x = 0) ∧
    ∀ j k, divergence (g.evolution j k) x = 0 := by
  have a := hp.laws i
  refine ⟨regular_field a.regular (increment_c1 l h i hw),a.density,a.mass,
    a.momentum,?_,a.piola,a.evolution⟩
  have he : divergence (p.field c i).total x = p.input c x i := a.energy
  change divergence (addE (increment l h w i) (p.field c i)).total x -
    (p.input c x i + supply l h r i x) = _
  rw [total_increment (x:=x) (f:=p.field c i) a.regular (increment_c1 l h i hw) a.mass,he,carry_rate d c i hw x]
  unfold supply
  split_ifs <;> ring

theorem interior_iff (d : Pair p l h b U) (hw : ContDiff ℝ 1 w)
    (r : Scalar) (hp : Interior p c x) :
    Interior (shift p l h w r) c x ↔ rate b U w x = r x := by
  constructor
  · intro hz
    have he := (balance_rows d hw r hp l).2.2.2.2.1
    have e : divergence ((shift p l h w r).field c l).total x =
        (shift p l h w r).input c x l := (hz.laws l).energy
    rw [e,sub_self] at he
    simpa [supply,d.apart,sub_eq_zero] using he.symm
  intro hx
  refine ⟨fun j => ?_,hp.viscosity,hp.reaction,hp.dissipate,
    (exchange_sum _ _ _ _ _ _ _).trans hp.energy⟩
  obtain ⟨hg,hr,hm,hv,he,ha,hf⟩ := balance_rows d hw r hp j
  refine ⟨hg,hr,hm,hv,sub_eq_zero.mp (he.trans ?_),ha,hf⟩
  simp [supply,hx]

/-- An unsolved scalar exchange gives the true thermal defect of each
constituent, with no hidden momentum or deformation contribution. -/
theorem defect (d : Pair p l h b U) (hw : ContDiff ℝ 1 w) (r : Scalar)
    (hp : Interior p c x) (i : I) :
    ((shift p l h w r).atPoint c x i).defect =
      supply l h (fun y => rate b U w y - r y) i x := by
  let a := (shift p l h w r).atPoint c x i
  obtain ⟨-, -,hm,hv,he,ha,hf⟩ := balance_rows d hw r hp i
  have m : divergence a.field.mass x = 0 := hm
  have v : ∀ j, divergence (a.field.momentum j) x = a.force j := hv
  have e : divergence a.field.total x - a.energyInput = _ := he
  have f : ∀ j, divergence (a.field.column j) x = 0 := ha
  have g : ∀ j k, divergence (a.field.evolution j k) x = 0 := hf
  change a.defect = _
  simp [Bulk.Point.defect,Bulk.Point.deformationResidual,show a.site = x from rfl,
    m,v,e,f,g,Bulk.dot,contract]

theorem residual_bound (d : Pair p l h b U) (hw : ContDiff ℝ 1 w) (r : Scalar)
    (hp : Interior p c x) (i : I) :
    |((shift p l h w r).atPoint c x i).defect| ≤ |rate b U w x - r x| := by
  rw [defect d hw r hp i]
  by_cases hl : i = l
  · simp [supply,hl,d.apart]
  by_cases hh : i = h
  · simp [supply,hh,d.apart.symm]
    exact (abs_sub_comm _ _).le
  simp [supply,hl,hh]

end Interior

section Face

variable [DecidableEq I] {p : Flow C E I} {l h i : I} {b U : ℝ} {w r : Scalar}
  {c : C} {x : X} {z : E}

section Surface

def addTrace (u : ℝ) (v : Face.Trace) : Face.Trace :=
  {v with thermal := v.thermal+u, entropy := Real.log (v.thermal+u)}

theorem trace_eq (p : Flow C E I) (w r : Scalar) (x : X)
    (c : C) (hi : i=l ∨ i=h) :
    let a := shift p l h w r
    traceAt (a.field c i) x (a.entropy c i x) =
      addTrace (increment l h w i x) (traceAt (p.field c i) x (p.entropy c i x)) := by
  dsimp only [shift]
  rw [if_pos hi]
  rfl

theorem same_face (p : Flow C E I) (w r : Scalar) (z : E) (hi : ¬(i=l ∨ i=h)) :
    (shift p l h w r).face z i = p.face z i := by
  have h' := not_or.mp hi
  have eq := fun c => unchanged p w r c h'.1 h'.2
  dsimp only [Flow.face]
  rw [(eq _).1,(eq _).2.1,(eq _).1,(eq _).2.1]
  rfl

theorem transmission (d : Pair p l h b U) (w r : Scalar) (j : (p.face z i).Laws) :
    ((shift p l h w r).face z i).Laws := by
  by_cases hi : i=l ∨ i=h
  · refine ⟨j.positive_minus,j.positive_plus,j.unit,?_⟩
    have hm : ((shift p l h w r).face z i).mode = .through := d.mode z i hi
    rw [hm]
    change traceAt _ _ _ = traceAt _ _ _
    have a := j.transmission
    rw [show (p.face z i).mode = .through from d.mode z i hi] at a
    rw [trace_eq p w r _ _ hi,trace_eq p w r _ _ hi]
    exact congrArg (addTrace _) (show (p.face z i).plus = (p.face z i).minus from a)
  rw [same_face p w r z hi]
  exact j

theorem surface_heat (d : Pair p l h b U) (w r : Scalar) (z : E) (i : I) :
    let a := (shift p l h w r).face z i
    let f := p.face z i
    a.compression = f.compression ∧ a.shock = f.shock ∧ a.slip = f.slip := by
  dsimp only
  by_cases hi : i=l ∨ i=h
  · have hz : ((shift p l h w r).face z i).mode = .through := d.mode z i hi
    have hf : (p.face z i).mode = .through := d.mode z i hi
    simp [Face.Pair.compression,Face.Pair.shock,Face.Pair.slip,hz,hf]
  rw [same_face p w r z hi]
  exact ⟨rfl,rfl,rfl⟩

theorem sheets [Fintype I] (d : Pair p l h b U) (w r : Scalar) :
    let a := shift p l h w r
    a.press = p.press ∧ a.shock = p.shock ∧ a.slip = p.slip :=
  ⟨funext fun s => sum_congr rfl fun j _ => (surface_heat d w r s j).1,
   funext fun s => sum_congr rfl fun j _ => (surface_heat d w r s j).2.1,
   funext fun s => sum_congr rfl fun j _ => (surface_heat d w r s j).2.2⟩

theorem compatible (l h : I) (w r : Scalar) (a : Compatible p) :
    Compatible (shift p l h w r) :=
  ⟨a.columns,a.matrix⟩

end Surface

variable [Fintype I] [Fintype C]

theorem solution_iff (d : Pair p l h b U) (hp : Solution p)
    (hw : ContDiff ℝ 1 w) (r : Scalar) :
    Solution (shift p l h w r) ↔
      ∀ c, ∀ᵐ x ∂volume.restrict (p.geo.cell c), rate b U w x = r x := by
  constructor
  · intro a c
    have e : ∀ᵐ x ∂volume.restrict (p.geo.cell c), Interior (shift p l h w r) c x :=
      a.interior c
    filter_upwards [hp.interior c,e] with x hx hh using (interior_iff d hw r hx).mp hh
  intro e
  refine ⟨hp.geometry,hp.cover,regular l h hw r hp.regular,fun c => ?_,?_⟩
  · change ∀ᵐ x ∂volume.restrict (p.geo.cell c), Interior (shift p l h w r) c x
    filter_upwards [hp.interior c,e c] with x hx hh using (interior_iff d hw r hx).mpr hh
  change ∀ᵐ z ∂p.geo.surface, ∀ i, ((shift p l h w r).face z i).Laws
  filter_upwards [hp.transmission] with z hz using fun i => transmission d w r (hz i)

end Face

section Totals

variable [DecidableEq I] {p : Flow C E I} {l h i : I} {b U : ℝ} {w r : Scalar}
  {c : C} {x : X} {z : E}

variable [Fintype I]

theorem mixed_sum (d : Pair p l h b U) (w : Scalar) (c : C) (k : Slot) (x : X) :
    (∑ j, (p.field c j).mass k x * increment l h w j x) = stream b U k x := by
  have eq (j : I) : (p.field c j).mass k x * increment l h w j x =
      stream b U k x * increment l h w j x := by
    by_cases hj : j=l ∨ j=h
    · rw [stream_eq d c hj]
    simp [increment,(not_or.mp hj).1,(not_or.mp hj).2]
  simp only [eq, ← mul_sum]
  simp [increment, sum_add_distrib]

theorem thermal_sum (d : Pair p l h b U) (w r : Scalar) :
    (shift p l h w r).sumCurrent Bulk.Field.thermal =
      fun c k x => p.sumCurrent Bulk.Field.thermal c k x + stream b U k x := by
  funext c k x
  simp only [Flow.sumCurrent,shift,thermal_eq,sum_add_distrib,mixed_sum d]

theorem total_sum (d : Pair p l h b U) (w r : Scalar) :
    (shift p l h w r).sumCurrent Bulk.Field.total =
      fun c k x => p.sumCurrent Bulk.Field.total c k x + stream b U k x := by
  funext c k x
  simp only [Flow.sumCurrent,shift,total_eq,sum_add_distrib,mixed_sum d]

theorem snapshot (d : Pair p l h b U) (w r v t : Scalar) :
    (shift p l h w r).snapshot = (shift p l h v t).snapshot := by
  unfold Flow.snapshot
  rw [thermal_sum d,total_sum d,thermal_sum d v t,total_sum d v t]
  rfl

theorem volume_heat (p : Flow C E I) (l h : I) (w r : Scalar) :
    let a := shift p l h w r
    a.compression = p.compression ∧ a.drag = p.drag ∧ a.visc = p.visc :=
  ⟨rfl,rfl,rfl⟩

theorem finite (d : Pair p l h b U) (w r : Scalar) {φ : Scalar} (f : FiniteHeat p φ) :
    FiniteHeat (shift p l h w r) φ := by
  obtain ⟨e,s,v⟩ := sheets d w r
  refine ⟨f.compression,f.drag,f.visc,?_,?_,?_⟩
  · rw [e]
    exact f.press
  · rw [s]
    exact f.shock
  · rw [v]
    exact f.slip

variable [Fintype C] {φ : Scalar}

theorem reversible (d : Pair p l h b U) (w r : Scalar) (φ : Scalar) :
    (shift p l h w r).reversible φ = p.reversible φ := by
  rw [Flow.reversible,(sheets d w r).1]
  rfl

theorem admissible (d : Pair p l h b U) (a : Admissible p φ)
    (hw : ContDiff ℝ 1 w) (he : ∀ c, ∀ᵐ x ∂volume.restrict (p.geo.cell c), rate b U w x = r x) :
    Admissible (shift p l h w r) φ :=
  ⟨(solution_iff d a.localLaws hw r).mpr he,compatible _ _ _ _ a.traces,
    a.test,finite d w r a.finite⟩

theorem weak (d : Pair p l h b U) (a : Admissible p φ)
    (hw : ContDiff ℝ 1 w) (he : ∀ c, ∀ᵐ x ∂volume.restrict (p.geo.cell c), rate b U w x = r x) :
    WeakSystem (shift p l h w r) φ :=
  let h' := admissible d a hw he
  weak_system h'.localLaws h'.traces h'.test h'.finite

end Totals

section Ledger

section Test

theorem stream_regular (b U : ℝ) (k : Slot) : ContDiff ℝ 1 (stream b U k) := by
  cases k using Fin.cases with
  | zero =>
    change ContDiff ℝ 1 (fun _ : X => (1 : ℝ))
    exact contDiff_const
  | succ j =>
    change ContDiff ℝ 1 (fun x : X => if j = 0 then U+b*x 2 else 0)
    by_cases h : j = 0
    · simp only [if_pos h]
      exact contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ (2 : Slot)))
    simp only [if_neg h]
    exact contDiff_const

theorem stream_flat (b U : ℝ) (k : Slot) (x : X) : dx k (stream b U k) x = 0 := by
  have d := along ((stream_regular b U k).differentiable le_rfl x) k
  have eq : (fun s => stream b U k (ray k x s)) = fun _ : ℝ => stream b U k x := by
    funext s
    cases k using Fin.cases with
    | zero => rfl
    | succ j =>
      by_cases hj : j = 0
      · subst j
        simp +decide [stream,ray,basis,Pi.single_apply]
      simp only [stream,Fin.cases_succ,if_neg hj]
  rw [eq] at d
  exact d.unique (hasDerivAt_const _ _)

/-- Even though there is an extra unit-mass current, each separate
temporal and spatial contribution vanishes for an admissible test. -/
theorem stream_test [Fintype C] {g : Geometry C E} {φ : Scalar}
    (v : Variation g) (t : Test g.zone φ) (b U : ℝ) (k : Slot) :
    (∑ c, ∫ x in g.cell c, stream b U k x * dx k φ x) = 0 := by
  let J := fun _ : C => stream b U
  have hs : Smooth J := fun _ => stream_regular b U
  have eq (c : C) : (∫ x in g.cell c, dx k (fun y => stream b U k y * φ y) x) =
      ∫ x in g.cell c, stream b U k x * dx k φ x := by
    simpa [J,stream_flat] using product_integral t hs c k
  have a := v.gauss k (fun _ y => stream b U k y * φ y)
    (fun _ => t.product (stream_regular b U k))
  simpa [eq, Geometry.edge] using a

theorem stream_silent [Fintype C] {g : Geometry C E} {φ : Scalar}
    (v : Variation g) (t : Test g.zone φ) {J : C → Current} (s : Smooth J)
    (b U : ℝ) (k : Slot) :
    (∑ c, ∫ x in g.cell c, (J c k x + stream b U k x)*dx k φ x) =
    (∑ c, ∫ x in g.cell c, J c k x * dx k φ x) := by
  have eq (c : C) :
      (∫ x in g.cell c, (J c k x + stream b U k x)*dx k φ x) =
      (∫ x in g.cell c, J c k x * dx k φ x) +
      (∫ x in g.cell c, stream b U k x * dx k φ x) := by
    have a : Integrable (fun x => J c k x * dx k φ x) volume :=
      ((s c k).continuous.mul (dx_cont t.smooth k)).integrable_of_hasCompactSupport
        (t.compact.fderiv_apply ℝ _).mul_left
    have g : Integrable (fun x => stream b U k x * dx k φ x) volume :=
      ((stream_regular b U k).continuous.mul (dx_cont t.smooth k)).integrable_of_hasCompactSupport
        (t.compact.fderiv_apply ℝ _).mul_left
    simp only [add_mul]
    exact integral_add a.restrict g.restrict
  simp only [eq,sum_add_distrib,stream_test v t,add_zero]

theorem stream_action [Fintype C] {g : Geometry C E} {φ : Scalar}
    (v : Variation g) (t : Test g.zone φ) {J : C → Current} (s : Smooth J)
    (b U : ℝ) :
    g.action φ (fun c k x => J c k x + stream b U k x) = g.action φ J := by
  unfold Geometry.action
  rw [sum_comm,sum_comm (f := fun c k => ∫ x in g.cell c, J c k x * dx k φ x)]
  exact congrArg Neg.neg (sum_congr rfl fun k _ => stream_silent v t s b U k)

end Test

variable [DecidableEq I] {p : Flow C E I} {l h i : I} {b U : ℝ} {w r : Scalar}
  {c : C} {x : X} {z : E}

variable [Fintype I] [Fintype C] {φ : Scalar}

theorem term (d : Pair p l h b U) (hp : Solution p)
    (t : Test p.geo.zone φ) (w r : Scalar) (k : Slot) :
    (shift p l h w r).term φ k = p.term φ k := by
  unfold Flow.term
  rw [thermal_sum d,show (shift p l h w r).geo = p.geo from rfl]
  exact congrArg Neg.neg (stream_silent hp.geometry t (sum_smooth p hp.regular.thermal) b U k)

theorem growth (d : Pair p l h b U) (hp : Solution p)
    (t : Test p.geo.zone φ) (w r : Scalar) :
    (shift p l h w r).growth φ = p.growth φ := term d hp t w r 0

theorem outflow (d : Pair p l h b U) (hp : Solution p)
    (t : Test p.geo.zone φ) (w r : Scalar) :
    (shift p l h w r).outflow φ = p.outflow φ :=
  sum_congr rfl fun j _ => term d hp t w r j.succ

theorem eight (d : Pair p l h b U) (hp : Solution p)
    (t : Test p.geo.zone φ) (w r : Scalar) (a : Readouts) :
    (shift p l h w r).eight φ a = p.eight φ a := by
  obtain ⟨-,s,v⟩ := sheets d w r
  rw [Flow.eight,s,v,growth d hp t]
  rfl

/-- The aggregate weak tests alone accept every transfer, even when the
individual energy equations fail on a set of positive measure. -/
theorem weak_blind (d : Pair p l h b U) (a : Admissible p φ) (w r : Scalar) :
    WeakSystem (shift p l h w r) φ := by
  have h₀ := weak_system a.localLaws a.traces a.test a.finite
  refine ⟨h₀.mass,h₀.momentum,?_,h₀.piola,h₀.transport,?_⟩
  · rw [total_sum d,show (shift p l h w r).geo = p.geo from rfl,
      stream_action a.localLaws.geometry a.test (sum_smooth p a.localLaws.regular.energy)]
    exact h₀.energy
  obtain ⟨-,s,v⟩ := sheets d w r
  rw [s,v,growth d a.localLaws a.test,outflow d a.localLaws a.test,reversible d]
  exact h₀.heating

end Ledger

section Exact

variable [DecidableEq I] {p : Flow C E I} {l h i : I} {b U : ℝ} {w r : Scalar}
  {c : C} {x : X} {z : E}

theorem rate_cont (b U : ℝ) (hw : ContDiff ℝ 1 w) : Continuous (rate b U w) :=
  (dx_cont hw 0).add ((continuous_const.add
    (continuous_const.mul (continuous_apply (2 : Slot)))).mul (dx_cont hw 1))

variable [Fintype C] [Fintype I]

theorem rate_ae (d : Pair p l h b U) (hp : Solution p) (hw : ContDiff ℝ 1 w)
    (a : Solution (shift p l h w r)) :
    ∀ᵐ x ∂volume.restrict p.geo.zone, rate b U w x = r x := by
  have hr := (solution_iff d hp hw r).mp a
  have h : ∀ᵐ x ∂volume.restrict p.geo.zone,
      ∀ c, x ∈ p.geo.cell c → rate b U w x = r x :=
    ae_all_iff.mpr fun c => ae_restrict_of_ae (ae_imp_of_ae_restrict (hr c))
  filter_upwards [hp.cover,h] with y hy ey
  obtain ⟨c,hc,-⟩ := hy
  exact ey c hc

theorem rate_on (d : Pair p l h b U) (hp : Solution p) (hw : ContDiff ℝ 1 w)
    (hr : ContinuousOn r p.geo.zone) (hd : p.geo.zone ⊆ closure (_root_.interior p.geo.zone))
    (a : Solution (shift p l h w r)) : Set.EqOn (rate b U w) r p.geo.zone :=
  Measure.eqOn_of_ae_eq (rate_ae d hp hw a) (rate_cont b U hw).continuousOn hr hd

/-- Graph partitions covering space-time make the transport law exact
even on the graph, provided that the two scalar rates are continuous. -/
theorem solution_univ_iff (d : Pair p l h b U) (hp : Solution p)
    (hw : ContDiff ℝ 1 w) (hr : Continuous r) (hz : p.geo.zone = Set.univ) :
    Solution (shift p l h w r) ↔ ∀ x, rate b U w x = r x := by
  constructor
  · intro a x
    exact rate_on d hp hw hr.continuousOn (by simp [hz]) a (by simp [hz])
  intro e
  exact (solution_iff d hp hw r).mpr fun _ => Filter.Eventually.of_forall e

theorem invalid {φ : Scalar} (d : Pair p l h b U) (hp : Admissible p φ)
    (hw : ContDiff ℝ 1 w) (hr : Continuous r) (hz : p.geo.zone = Set.univ)
    (hbad : rate b U w x ≠ r x) (a : Readouts) :
    WeakSystem (shift p l h w r) φ ∧ (shift p l h w r).eight φ a = p.eight φ a ∧
    ¬Solution (shift p l h w r) :=
  ⟨weak_blind d hp w r,eight d hp.localLaws hp.test w r a,fun e =>
    hbad ((solution_univ_iff d hp.localLaws hw hr hz).mp e x)⟩

end Exact

section Rows

variable [DecidableEq I] {p : Flow C E I} {l h i : I} {b U : ℝ} {w r : Scalar}
  {c : C} {x : X} {z : E}

variable [Fintype I] {ε : ℝ}

theorem row_identity (d : Pair p l h b U) (hw : ContDiff ℝ 1 w)
    (r : Scalar) (hp : Interior p c x) (i : I) :
    ((shift p l h w r).atPoint c x i).residuals =
      Bulk.row (supply l h (fun y => rate b U w y - r y) i x) 0 0 0 0 := by
  obtain ⟨-, -,hm,hv,he,ha,hf⟩ := balance_rows d hw r hp i
  simp only [Bulk.Point.residuals,Flow.atPoint,hm,hv,he,ha,hf,sub_self]
  rfl

theorem row_bound (d : Pair p l h b U) (hw : ContDiff ℝ 1 w)
    (r : Scalar) (hp : Interior p c x) :
    (∀ i j, |((shift p l h w r).atPoint c x i).residuals j| ≤ ε) ↔
      |rate b U w x - r x| ≤ ε := by
  simp only [row_identity d hw r hp]
  constructor
  · intro s
    simpa [Bulk.row,supply,d.apart] using s l (.inl ())
  intro he i j
  have hn := (abs_nonneg _).trans he
  rcases j with j|j
  · have a := residual_bound d hw r hp i
    rw [defect d hw r hp i] at a
    exact a.trans he
  rcases j with j|j
  · exact (abs_zero (α:=ℝ)).le.trans hn
  rcases j with j|j
  · exact (abs_zero (α:=ℝ)).le.trans hn
  rcases j with j|j <;> exact (abs_zero (α:=ℝ)).le.trans hn

/-- The site condition is imposed simultaneously for all 17 rows per
constituent. The ambient cell can meet shocks or material sheets. -/
def Within (p : Flow C E I) (ε : ℝ) :=
  ∀ c, ∀ᵐ x ∂volume.restrict (p.geo.cell c), ∀ i j, |(p.atPoint c x i).residuals j| ≤ ε

variable [Fintype C]

theorem within_iff (d : Pair p l h b U) (hp : Solution p) (hw : ContDiff ℝ 1 w) (r : Scalar) :
    Within (shift p l h w r) ε ↔
    ∀ c, ∀ᵐ x ∂volume.restrict (p.geo.cell c), |rate b U w x - r x| ≤ ε := by
  constructor
  · intro hq c
    have a : ∀ᵐ x ∂volume.restrict (p.geo.cell c), ∀ i j,
        |((shift p l h w r).atPoint c x i).residuals j| ≤ ε := hq c
    filter_upwards [hp.interior c,a] with x hx q using (row_bound d hw r hx).mp q
  intro hq c
  change ∀ᵐ x ∂volume.restrict (p.geo.cell c), ∀ i j,
    |((shift p l h w r).atPoint c x i).residuals j| ≤ ε
  filter_upwards [hp.interior c,hq c] with x hx q using (row_bound d hw r hx).mpr q

theorem within_univ_iff (d : Pair p l h b U) (hp : Solution p)
    (hw : ContDiff ℝ 1 w) (hr : Continuous r) (hz : p.geo.zone = Set.univ) :
    Within (shift p l h w r) ε ↔ ∀ x, |rate b U w x - r x| ≤ ε := by
  rw [within_iff d hp hw]
  constructor
  · intro ha
    have f := hp.cover
    rw [hz, Measure.restrict_univ] at f
    have eq : ∀ᵐ x ∂volume, |rate b U w x - r x| ≤ ε := by
      have a : ∀ᵐ x ∂volume, ∀ c, x ∈ p.geo.cell c → |rate b U w x - r x| ≤ ε :=
        ae_all_iff.mpr fun c => ae_imp_of_ae_restrict (ha c)
      filter_upwards [f,a] with x hx q
      obtain ⟨c,hc,-⟩ := hx
      exact q c hc
    have k : IsClosed {x | |rate b U w x - r x| ≤ ε} :=
      isClosed_le ((rate_cont b U hw).sub hr).abs continuous_const
    exact fun x => closure_minimal (Set.Subset.refl _) k (Measure.dense_of_ae eq x)
  intro he c
  exact Filter.Eventually.of_forall he

end Rows

section Entropy

variable [DecidableEq I] {p : Flow C E I} {l h i : I} {b U : ℝ} {w r : Scalar}
  {c : C} {x : X} {z : E}

theorem recover_c1 [Nonempty C] [Fintype I] [Fintype C] (d : Pair p l h b U)
    (a : Solution (shift p l h w r)) : ContDiff ℝ 1 w := by
  let c := Classical.arbitrary C
  have ht := a.regular.thermal l c 0
  have e : w = fun x => (shift p l h w r).current l Bulk.Field.thermal c 0 x -
      (1+b^2*x 0) := by
    funext x
    have hr : ((shift p l h w r).field c l).ρ x = 1 := d.rho c l (.inl rfl) x
    simp only [Flow.current,Bulk.Field.thermal,Bulk.Field.mass,Fin.cases_zero,hr,one_mul,
      add_zero,(cold d w r c x).1]
    ring
  rw [e]
  exact ht.sub (contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Slot))))

theorem exact_regular_iff [Nonempty C] [Fintype I] [Fintype C] (d : Pair p l h b U)
    (hp : Solution p) (hr : Continuous r) (hz : p.geo.zone = Set.univ) :
    Solution (shift p l h w r) ↔ ContDiff ℝ 1 w ∧ ∀ y, rate b U w y = r y := by
  constructor
  · intro a
    have hw := recover_c1 d a
    exact ⟨hw,(solution_univ_iff d hp hw hr hz).mp a⟩
  rintro ⟨hw,e⟩
  exact (solution_univ_iff d hp hw hr hz).mpr e

section Entropy

variable {u : Scalar}

theorem advect_log (b U : ℝ) (h : ContDiff ℝ 1 u) (hx : 0 < 1+b^2*x 0+u x) :
    rate b U (fun y => Real.log (1+b^2*y 0+u y)) x =
      (b^2 + rate b U u x) / (1+b^2*x 0+u x) := by
  have v (k : Slot) :
      dx k (fun y => Real.log (1+b^2*y 0+u y)) x =
      (b^2*basis k 0 + dx k u x) / (1+b^2*x 0+u x) := by
    have hz := (h.differentiable le_rfl x)
    have a : HasDerivAt (fun s => ray k x s 0) (basis k 0) 0 := by
      simpa [ray] using ((hasDerivAt_id' (0:ℝ)).mul_const (basis k 0)).const_add (x 0)
    have b₁ := (((a.const_mul (b^2)).const_add 1).add (along hz k)).log
      (by simpa [ray_zero] using hx.ne')
    have hb : DifferentiableAt ℝ (fun y : X => Real.log (1+b^2*y 0+u y)) x :=
      (((differentiableAt_apply 0 x).const_mul (b^2)).const_add 1 |>.add hz).log hx.ne'
    simpa only [ray_zero] using (along hb k).unique b₁
  rw [rate,rate,v,v]
  simp +decide [basis,Pi.single_apply]
  ring

theorem entropy_rates (d : Pair p l h b U) (hw : ContDiff ℝ 1 w)
    (he : rate b U w x = r x) (c : C) (hl : 0 < 1+b^2*x 0 + w x)
    (hh : 0 < 1+b^2*x 0 + (1-w x)) :
    let a := shift p l h w r
    rate b U (a.entropy c l) x = (b^2+r x)/((a.field c l).e x) ∧
    rate b U (a.entropy c h) x = (b^2-r x)/((a.field c h).e x) := by
  have hv : ContDiff ℝ 1 (fun y => 1-w y) := contDiff_const.sub hw
  have l₁ := funext fun y => (cold d w r c y).2.2
  have h₁ := funext fun y => (hot d w r c y).2.2
  dsimp only
  rw [l₁,h₁,(cold d w r c x).1,(hot d w r c x).1,advect_log b U hw hl,
    advect_log b U hv hh,rate_neg b U hw,he,sub_eq_add_neg]
  exact ⟨rfl,rfl⟩

theorem entropy_production (d : Pair p l h b U) (hw : ContDiff ℝ 1 w)
    (he : rate b U w x = r x) (c : C) (hl : 0 < 1+b^2*x 0 + w x)
    (hh : 0 < 1+b^2*x 0 + (1-w x)) (hd : 0 ≤ r x * (1-2*w x)) :
    let a := shift p l h w r
    0 ≤ rate b U (a.entropy c l) x + rate b U (a.entropy c h) x := by
  obtain ⟨v,t⟩ := entropy_rates d hw he c hl hh
  dsimp only
  rw [v,t,(cold d w r c x).1,(hot d w r c x).1,div_add_div _ _ hl.ne' hh.ne']
  apply div_nonneg _ (mul_pos hl hh).le
  nlinarith only [hd,mul_nonneg (sq_nonneg b) hl.le,mul_nonneg (sq_nonneg b) hh.le]

end Entropy

end Entropy

end Kasumi.Carrier
end

#print axioms Kasumi.Carrier.cold
#print axioms Kasumi.Carrier.hot
#print axioms Kasumi.Carrier.unchanged
#print axioms Kasumi.Carrier.coincide
#print axioms Kasumi.Carrier.increment_c1
#print axioms Kasumi.Carrier.supply_sum
#print axioms Kasumi.Carrier.exchange_sum
#print axioms Kasumi.Carrier.thermal_eq
#print axioms Kasumi.Carrier.total_eq
#print axioms Kasumi.Carrier.regular_field
#print axioms Kasumi.Carrier.total_increment
#print axioms Kasumi.Carrier.rate_neg
#print axioms Kasumi.Carrier.stream_eq
#print axioms Kasumi.Carrier.stream_product
#print axioms Kasumi.Carrier.carry_rate
#print axioms Kasumi.Carrier.regular
#print axioms Kasumi.Carrier.balance_rows
#print axioms Kasumi.Carrier.interior_iff
#print axioms Kasumi.Carrier.defect
#print axioms Kasumi.Carrier.residual_bound
#print axioms Kasumi.Carrier.trace_eq
#print axioms Kasumi.Carrier.same_face
#print axioms Kasumi.Carrier.transmission
#print axioms Kasumi.Carrier.surface_heat
#print axioms Kasumi.Carrier.sheets
#print axioms Kasumi.Carrier.compatible
#print axioms Kasumi.Carrier.solution_iff
#print axioms Kasumi.Carrier.mixed_sum
#print axioms Kasumi.Carrier.thermal_sum
#print axioms Kasumi.Carrier.total_sum
#print axioms Kasumi.Carrier.snapshot
#print axioms Kasumi.Carrier.volume_heat
#print axioms Kasumi.Carrier.finite
#print axioms Kasumi.Carrier.reversible
#print axioms Kasumi.Carrier.admissible
#print axioms Kasumi.Carrier.weak
#print axioms Kasumi.Carrier.stream_regular
#print axioms Kasumi.Carrier.stream_flat
#print axioms Kasumi.Carrier.stream_test
#print axioms Kasumi.Carrier.stream_silent
#print axioms Kasumi.Carrier.stream_action
#print axioms Kasumi.Carrier.term
#print axioms Kasumi.Carrier.growth
#print axioms Kasumi.Carrier.outflow
#print axioms Kasumi.Carrier.eight
#print axioms Kasumi.Carrier.weak_blind
#print axioms Kasumi.Carrier.rate_cont
#print axioms Kasumi.Carrier.rate_ae
#print axioms Kasumi.Carrier.rate_on
#print axioms Kasumi.Carrier.solution_univ_iff
#print axioms Kasumi.Carrier.invalid
#print axioms Kasumi.Carrier.row_identity
#print axioms Kasumi.Carrier.row_bound
#print axioms Kasumi.Carrier.within_iff
#print axioms Kasumi.Carrier.within_univ_iff
#print axioms Kasumi.Carrier.recover_c1
#print axioms Kasumi.Carrier.exact_regular_iff
#print axioms Kasumi.Carrier.advect_log
#print axioms Kasumi.Carrier.entropy_rates
#print axioms Kasumi.Carrier.entropy_production
