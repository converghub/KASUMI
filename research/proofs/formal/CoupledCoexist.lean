import CoupledFront
import CoupledTurn
import CoupledUnion

/-! Exact coexistence in one column. The coefficient matrix is block
diagonal. No new coupling between these four subsystems is asserted.
The shock and the sliding material surface use the same plane. -/
noncomputable section
namespace Kasumi.Coupled.Coexist
open Finset MeasureTheory Chart Seam Balance Example
open Crossing (Profile Params branch up down)
open Union (join)

theorem horizontal : unit 0 = ![1,0,0] := by
  funext i
  fin_cases i <;> simp [unit,basis,Pi.single_apply]

theorem moving (f : Profile) (p : Params) (D : ℝ) :
    Valid (pair 0 D (branch f p (up p) D) (branch f p (down p) D)
      (Crossing.work f p D) (Crossing.heat f p D) (fun _ => 0)) := by
  apply together
  · exact pure_smooth (Crossing.equations f p _ D) (Crossing.zero_work f p _ D)
      (Crossing.zero_loss f p _ D)
  · exact pure_smooth (Crossing.equations f p _ D) (Crossing.zero_work f p _ D)
      (Crossing.zero_loss f p _ D)
  · exact Crossing.work_continuous _ _ _
  · exact Crossing.heat_continuous _ _ _
  · exact continuous_const
  · intro x _
    rw [horizontal]
    exact Crossing.joint _ _ _ _

abbrev Label := Unit ⊕ Unit ⊕ Bool ⊕ Bool

def side (f : Profile) (p : Params) (B u : ℝ) (s : Bool) : Mixture Label :=
  join (pure (branch f p (if s then down p else up p) 0))
    (join (pure (Turn.layer 1 (if s then 1 else 0)))
      (join Relax.pair (Shear.family B u)))

def interface (f : Profile) (p : Params) : Surface :=
  ⟨Crossing.work f p 0 ∘ face 0 0,Crossing.heat f p 0 ∘ face 0 0,fun _ => 1⟩

def column (f : Profile) (p : Params) (B u : ℝ) : Column Label 1 :=
  ⟨box 0,![tile (side f p B u false) (-1) 0,tile (side f p B u true) 0 0],
    fun _ => interface f p⟩

def result (f : Profile) (p : Params) (B u : ℝ) := ledger (column f p B u)

variable (f : Profile) (p : Params) {B u : ℝ}

theorem smooth (h : u ∈ Set.Icc 0 B) (s : Bool) : Smooth (side f p B u s) :=
  Union.smooth (pure_smooth (Crossing.equations f p _ 0) (Crossing.zero_work f p _ 0)
    (Crossing.zero_loss f p _ 0)) (Union.smooth
      (pure_smooth (fun z => Turn.equations _ _ z one_pos.le) (Turn.work _ _)
        (Turn.rate _ _)) (Union.smooth relax_smooth (shear_smooth h)))

def shockPart (q : ℝ) : Label → ℝ := Sum.elim (fun _ => q) (fun _ => 0)
def slipPart : Label → ℝ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))

theorem event (B u : ℝ) (y : Vec) :
    Event (box 0) (tile (side f p B u false) (-1) 0)
      (tile (side f p B u true) 0 0) (interface f p) y := by
  let x := face 0 0 y
  have a : x 1 = 0 := by
    have b : point (box 0) 0 y (0 : Axis).succ = 0 := Fin.insertNth_apply_same _ _ _
    simpa [x,face,warp,shift] using b
  have left := matching 0 0 y (side f p B u false) 1
  have right := matching 0 0 y (side f p B u true) 0
  simp only [Pi.one_apply,Pi.zero_apply,neg_zero] at left right
  refine ⟨x,unit 0,0,1,shockPart (Crossing.work f p 0 x),shockPart (Crossing.heat f p 0 x),
    slipPart,one_pos,?_,left,right,?_,?_,?_,?_⟩
  · rw [horizontal]
    norm_num [PhaseAffine.dot,Fin.sum_univ_three,Contact.last3]
  · rw [horizontal]
    rintro (_|(_|i))
    · exact Crossing.joint f p 0 x
    · exact Turn.junction 1 x one_pos.le a
    · exact Joint.pass rfl rfl
  · simp [shockPart,Fintype.sum_sum_type,interface,x]
  · simp [shockPart,Fintype.sum_sum_type,interface,x]
  · simp [slipPart,Fintype.sum_sum_type,interface]

theorem valid (h : u ∈ Set.Icc 0 B) : Valid (column f p B u) := by
  constructor
  · intro i
    fin_cases i
    · exact regular (smooth f p h false) 0 (-1) 0
    · exact regular (smooth f p h true) 0 0 0
  · intro i
    have ii : i = 0 := Subsingleton.elim _ _
    subst i
    have a := cap_integrable (smooth f p h false) 0 0 1
    have b := cap_integrable (smooth f p h true) 0 0 0
    simp only [Pi.one_apply,Pi.zero_apply,neg_zero] at a b
    exact ⟨Filter.Eventually.of_forall (event f p B u),a,b,
      ((Crossing.work_continuous f p 0).comp (face_cont 0 0)).integrableOn_Icc,
      ((Crossing.heat_continuous f p 0).comp (face_cont 0 0)).integrableOn_Icc,
      (continuous_const (y := (1 : ℝ))).integrableOn_Icc⟩

theorem rates (B u : ℝ) (s : Bool) (x : X) :
    loss (side f p B u s) false x = 1 + u ∧ loss (side f p B u s) true x = B-u ∧
    drag (side f p B u s) x = drag Relax.pair x := by
  have a (b : Body) : drag (pure b) x = 0 := by
    simp [Example.pure,drag,PhaseDrag.heat]
  have g (b : Body) (k : Bool) :
      loss (pure b) k x = if b.solid = k then viscosity b x else 0 := by
    simp [Example.pure,loss]
  obtain ⟨l,r,d,_⟩ := Shear.rates x B u
  have e (c : ℝ) : (Turn.layer 1 c).solid = false := rfl
  simp only [side,Union.loss_add,Union.drag_add,g,a,l,r,d,Relax.visc,Crossing.zero_loss,
    Turn.rate,ite_self,zero_add,add_zero,e]
  simp

theorem volumes (B u : ℝ) :
    (result f p B u).fluid = 2 * (1 + u) ∧ (result f p B u).solid = 2 * (B-u) := by
  have e (b : Bool) (r : ℝ) (h : ∀ s x, loss (side f p B u s) b x = r) :
      integrate (column f p B u) (fun m => loss m b) = 2*r := by
    unfold integrate
    rw [Fin.sum_univ_two,two_mul]
    exact congrArg₂ (· + ·)
      (bulk_const 0 (-1) 0 r (side f p B u false) (h false))
      (bulk_const 0 0 0 r (side f p B u true) (h true))
  exact ⟨e _ _ (fun s x => (rates f p B u s x).1),
    e _ _ (fun s x => (rates f p B u s x).2.1)⟩

theorem surfaces (B u : ℝ) :
    0 < (result f p B u).front ∧ (result f p B u).slip = 1 := by
  constructor
  · change 0 < surface (column f p B u) Surface.shock
    rw [surface,Fin.sum_univ_one]
    exact positive_integral (plane_total 0)
      (((Crossing.heat_continuous f p 0).comp (face_cont 0 0)).integrableOn_Icc)
      (fun _ => Crossing.heat_pos _ _ _ _)
  · change surface (column f p B u) Surface.slip = 1
    rw [surface,Fin.sum_univ_one]
    exact plane_const 0 1

theorem drag_pos (h : u ∈ Set.Icc 0 B) : 0 < (result f p B u).drag := by
  have a (s : Bool) (d : ℝ) :
      0 < amount (box 0) (tile (side f p B u s) d 0) (drag (side f p B u s)) := by
    refine positive_integral (cube_total 0) (regular (smooth f p h s) 0 d 0).friction ?_
    intro x
    change 0 < weight (0 : Axis).succ (shift d 0) x * drag (side f p B u s) _
    rw [unit_weight,one_mul,(rates f p B u s _).2.2]
    exact Relax.heat_pos _
  change 0 < integrate (column f p B u) drag
  rw [integrate,Fin.sum_univ_two]
  exact add_pos (a false (-1)) (a true 0)

theorem all_positive (h : u ∈ Set.Ioo 0 B) :
    Valid (column f p B u) ∧ Closed (result f p B u) ∧
    ∀ i, 0 < heats (result f p B u) i := by
  have a := Set.Ioo_subset_Icc_self h
  refine ⟨valid f p a,five (valid f p a),?_⟩
  have m := surfaces f p B u
  have v := volumes f p B u
  intro i
  fin_cases i
  · exact m.1
  · exact drag_pos f p a
  · exact lt_of_lt_of_eq (mul_pos (by norm_num) (add_pos one_pos h.1)) v.1.symm
  · exact lt_of_lt_of_eq (mul_pos (by norm_num) (sub_pos.mpr h.2)) v.2.symm
  · exact lt_of_lt_of_eq one_pos m.2.symm

/-- Observation at each point of the smooth extensions on both sides.
The shock and slip measurements and volumetric drag are also available. -/
structure Observation where
  thermalFlux : Bool → Current
  totalFlux : Bool → Current
  impulse : Bool → Axis → Current
  material : Bool → Label → Current
  speed : Bool → Label → X → Vec
  deformation : Bool → Label → X → Mat
  dragRate : Bool → Scalar
  surface : Surface

def observe (B u : ℝ) : Observation where
  thermalFlux := fun s => current (side f p B u s)
  totalFlux := fun s k z => ∑ i, total ((side f p B u s).phase i) k z
  impulse := fun s a k z => ∑ i, momentum ((side f p B u s).phase i) a k z
  material := fun s i => mass ((side f p B u s).phase i)
  speed := fun s i => ((side f p B u s).phase i).v
  deformation := fun s i => ((side f p B u s).phase i).F
  dragRate := fun s => drag (side f p B u s)
  surface := interface f p

theorem identical (B u v : ℝ) : observe f p B u = observe f p B v := by
  unfold observe
  rw [Observation.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · funext s k x
    simp only [side,Union.current_add,Shear.same_thermal B u v]
  · funext s k x
    have a : (∑ i, total ((Shear.family B u).phase i) k x) =
        ∑ i, total ((Shear.family B v).phase i) k x :=
      congrFun (congrFun (Shear.same_total B u v) k) x
    simp only [side,Union.total_add,a]
  · funext s j k x
    have a : (∑ i, momentum ((Shear.family B u).phase i) j k x) =
        ∑ i, momentum ((Shear.family B v).phase i) j k x :=
      congrFun (congrFun (congrFun (Shear.same_momentum B u v) j) k) x
    simp only [side,Union.momentum_add,a]
  · funext s i
    rcases i with _|(_|(_|_)) <;> rfl
  · funext s i
    rcases i with _|(_|(_|_)) <;> rfl
  · funext s i
    rcases i with _|(_|(_|_)) <;> rfl
  · funext s x
    rw [(rates f p B u s x).2.2,(rates f p B v s x).2.2]

theorem fixed_drag (B u v : ℝ) :
    (result f p B u).drag = (result f p B v).drag := by
  have transfer (s : Bool) (d : ℝ) :
      amount (box 0) (tile (side f p B u s) d 0) (drag (side f p B u s)) =
        amount (box 0) (tile (side f p B v s) d 0) (drag (side f p B v s)) := by
    have a (w : ℝ) : drag (side f p B w s) = drag Relax.pair :=
      funext fun x => (rates f p B w s x).2.2
    rw [a u,a v]
    rfl
  change integrate (column f p B u) drag = integrate (column f p B v) drag
  unfold integrate
  rw [Fin.sum_univ_two,Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (transfer false (-1)) (transfer true 0)

theorem gap (B u v : ℝ) (i : Fin 5) :
    |heats (result f p B u) i - heats (result f p B v) i| ≤ 2 * |u-v| := by
  fin_cases i
  · change |(result f p B u).front - (result f p B u).front| ≤ _
    rw [sub_self,abs_zero]
    positivity
  · change |(result f p B u).drag - (result f p B v).drag| ≤ _
    rw [fixed_drag f p B u v,sub_self,abs_zero]
    positivity
  · change |(result f p B u).fluid - (result f p B v).fluid| ≤ _
    rw [(volumes f p B u).1,(volumes f p B v).1,←mul_sub,add_sub_add_left_eq_sub,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  · change |(result f p B u).solid - (result f p B v).solid| ≤ _
    rw [(volumes f p B u).2,(volumes f p B v).2,←mul_sub,sub_sub_sub_cancel_left,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_sub_comm v]
  · change |(result f p B u).slip - (result f p B u).slip| ≤ _
    rw [sub_self,abs_zero]
    positivity

/-- Every candidate solves the equations, and each heat is strictly positive.
The minimax bound is over actual solutions in this family. -/
theorem minimax {l r : ℝ} (hl : 0 < l) (hr : r < B) (h : l ≤ r) (R : ℝ) :
    (∀ u ∈ Set.Icc l r, Valid (column f p B u) ∧ Closed (result f p B u) ∧
      ∀ i, 0 < heats (result f p B u) i) ∧
    ((∃ estimate : Observation → Fin 5 → ℝ, ∀ u ∈ Set.Icc l r, ∀ i,
        |estimate (observe f p B u) i - heats (result f p B u) i| ≤ R) ↔ r-l ≤ R) := by
  refine ⟨fun _ hu => all_positive f p ⟨hl.trans_le hu.1,hu.2.trans_lt hr⟩,?_⟩
  constructor
  · rintro ⟨estimate,ok⟩
    have a : |estimate (observe f p B l) 2 - (result f p B l).fluid| ≤ R :=
      ok l ⟨le_rfl,h⟩ 2
    have b : |estimate (observe f p B r) 2 - (result f p B r).fluid| ≤ R :=
      ok r ⟨h,le_rfl⟩ 2
    rw [(volumes f p B l).1] at a
    rw [identical f p B r l,(volumes f p B r).1] at b
    linarith only [abs_le.mp a,abs_le.mp b]
  · intro hR
    refine ⟨fun _ => heats (result f p B ((l+r)/2)),fun u hu i => ?_⟩
    refine (gap f p B _ _ i).trans ?_
    have a : |(l+r)/2-u| ≤ (r-l)/2 := by
      rw [abs_le]
      constructor <;> linarith only [hu.1,hu.2]
    linarith only [a,hR]

end Kasumi.Coupled.Coexist
#print axioms Kasumi.Coupled.Coexist.horizontal
#print axioms Kasumi.Coupled.Coexist.moving
#print axioms Kasumi.Coupled.Coexist.smooth
#print axioms Kasumi.Coupled.Coexist.event
#print axioms Kasumi.Coupled.Coexist.valid
#print axioms Kasumi.Coupled.Coexist.rates
#print axioms Kasumi.Coupled.Coexist.volumes
#print axioms Kasumi.Coupled.Coexist.surfaces
#print axioms Kasumi.Coupled.Coexist.drag_pos
#print axioms Kasumi.Coupled.Coexist.all_positive
#print axioms Kasumi.Coupled.Coexist.identical
#print axioms Kasumi.Coupled.Coexist.fixed_drag
#print axioms Kasumi.Coupled.Coexist.gap
#print axioms Kasumi.Coupled.Coexist.minimax
