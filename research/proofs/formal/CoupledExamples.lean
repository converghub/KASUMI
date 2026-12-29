import CoupledBalance
import CoupledShear
import CoupledRelax

/-! Witnesses for the integrated theorem. Unit reference boxes, with
two independent traces evaluated on the plane x_j = D t. -/
noncomputable section
namespace Kasumi.Coupled.Example
open Finset MeasureTheory Chart Seam Balance PhaseAffine

def box (j : Axis) : Box := ⟨0,1,fun _ => zero_le_one,j⟩
def shift (d D : ℝ) : Scalar := fun x => d + D * x 0
def unit (j : Axis) : Vec := fun k => basis j.succ k.succ
def face (j : Axis) (D : ℝ) (y : Vec) : X :=
  warp j.succ (shift 0 D) (point (box j) 0 y)

variable {I : Type*} [Fintype I]
def tile (m : Mixture I) (d D : ℝ) : Tile I := ⟨shift d D,m⟩
def single (m : Mixture I) : Column I 0 :=
  ⟨box 0,fun _ => tile m 0 0,Fin.elim0⟩

theorem shift_rate (d D : ℝ) (z : X) (k : Slot) :
    dx k (shift d D) z = D * basis k 0 := by
  have a : DifferentiableAt ℝ (shift d D) z := by unfold shift; fun_prop
  apply (along a k).unique
  unfold shift ray
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have t := ((hasDerivAt_id' (0 : ℝ)).mul_const (basis k 0)).const_add (z 0)
  simpa using ((t.const_mul D).const_add d)

theorem unit_weight (d D : ℝ) (z : X) (j : Axis) :
    weight j.succ (shift d D) z = 1 := by
  simp [weight,shift_rate,basis,Pi.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero j))]

theorem point_cont (B : Box) (t : X) : Continuous (point B t) := by
  apply continuous_pi
  intro i
  by_cases a : i = dir B
  · subst i
    simp only [point,Fin.insertNth_apply_same]
    exact continuous_const
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq a
    simp only [point,Fin.insertNth_apply_succAbove]
    exact continuous_apply _

theorem face_cont (j : Axis) (D : ℝ) : Continuous (face j D) := by
  have a : Continuous (warp j.succ (shift 0 D)) := by unfold warp shift; fun_prop
  exact a.comp (point_cont (box j) 0)

omit [Fintype I] in
theorem matching (j : Axis) (D : ℝ) (y : Vec) (m : Mixture I) (t : X) :
    Matches (box j) (tile m (-t j.succ) D) t y (face j D y) (unit j) D 1 := by
  constructor
  · let x := point (box j) t y
    let z := point (box j) 0 y
    have a : x - z = t j.succ • basis j.succ := by
      unfold x z point
      rw [Fin.insertNth_sub_same]
      simp [basis,dir,box,←Pi.single_smul]
    have b : x 0 = z 0 := by
      have e := congrFun a 0
      simpa [basis,Pi.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero j)),sub_eq_zero] using e
    change x + (-t j.succ + D * x 0) • basis j.succ =
      z + (0 + D * z 0) • basis j.succ
    rw [b,zero_add,add_smul,neg_smul,←a]
    abel
  · intro i
    change normal j.succ (shift _ D) _ i = 1 * unit j i
    rw [normal,unit_weight,shift_rate]
    simp [unit,basis,Pi.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero i))]
  · simp [tile,shift_rate,basis]

structure Smooth (m : Mixture I) : Prop where
  system : ∀ z, System m z
  comp : Continuous (compression m)
  heat : Continuous (drag m)
  viscosity : ∀ a, Continuous (loss m a)

theorem regular {m : Mixture I} (h : Smooth m) (j : Axis) (d D : ℝ) :
    Solution (box j) (tile m d D) := by
  have a : ContDiff ℝ 2 (shift d D) :=
    contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Slot)))
  have b : Continuous (warp j.succ (shift d D)) := by unfold warp shift; fun_prop
  have c (s : Scalar) (hs : Continuous s) :
      Integrable (weighted (box j) (tile m d D) s) (cube (box j)) := by
    have e : weighted (box j) (tile m d D) s = s ∘ warp j.succ (shift d D) := by
      funext x
      simp [weighted,dir,box,tile,unit_weight,physical]
    rw [e]
    exact (hs.comp b).integrableOn_Icc
  exact ⟨fun _ _ => a.contDiffAt,fun x _ => (unit_weight d D x j).symm ▸ zero_lt_one,
    fun _ _ => h.system _,c _ h.comp,c _ h.heat,fun i => c _ (h.viscosity i)⟩

theorem single_valid {m : Mixture I} (h : Smooth m) : Valid (single m) :=
  ⟨fun _ => regular h 0 0 0,fun i => Fin.elim0 i⟩

theorem cube_total (j : Axis) : cube (box j) Set.univ = 1 := by
  simp [cube,Measure.restrict_apply_univ,Real.volume_Icc_pi,box]

theorem plane_total (j : Axis) : plane (box j) (dir (box j)) Set.univ = 1 := by
  simp [plane,Measure.restrict_apply_univ,Real.volume_Icc_pi,box]

omit [Fintype I] in
theorem bulk_const (j : Axis) (d D r : ℝ) (m : Mixture I) {s : Scalar}
    (h : ∀ x, s x = r) : amount (box j) (tile m d D) s = r := by
  have a : weighted (box j) (tile m d D) s = fun _ => r := by
    funext x
    simp only [weighted,tile,dir,box,unit_weight,h,one_mul]
  rw [amount,a,integral_const,Measure.real,cube_total]
  simp

theorem plane_const (j : Axis) (r : ℝ) : area (box j) (fun _ => r) = r := by
  rw [area,integral_const,Measure.real,plane_total]
  simp

theorem shear_smooth {B u : ℝ} (h : u ∈ Set.Icc 0 B) : Smooth (Shear.family B u) := by
  refine ⟨fun z => Shear.solution z h,?_,?_,?_⟩
  · rw [show compression (Shear.family B u) = fun _ => 0 from
      funext fun z => (Shear.rates z B u).2.2.2]
    exact continuous_const
  · rw [show drag (Shear.family B u) = fun _ => 0 from
      funext fun z => (Shear.rates z B u).2.2.1]
    exact continuous_const
  · rintro (_|_)
    · rw [show loss (Shear.family B u) false = fun _ => u from
        funext fun z => (Shear.rates z B u).1]
      exact continuous_const
    · rw [show loss (Shear.family B u) true = fun _ => B-u from
        funext fun z => (Shear.rates z B u).2.1]
      exact continuous_const

omit [Fintype I] in
theorem one_integral (m : Mixture I) (f : Mixture I → Scalar) :
    integrate (single m) f = amount (box 0) (tile m 0 0) (f m) := by
  unfold integrate
  exact Fin.sum_univ_one (fun i => amount (single m).B ((single m).T i) (f ((single m).T i).m))

theorem shear_column {B u : ℝ} (h : u ∈ Set.Icc 0 B) :
    let c := single (Shear.family B u)
    Valid c ∧ (ledger c).fluid = u ∧ (ledger c).solid = B-u ∧
    (ledger c).drag = 0 ∧ (ledger c).front = 0 ∧ (ledger c).slip = 0 := by
  intro c
  refine ⟨single_valid (shear_smooth h),?_⟩
  simp only [c,ledger,one_integral,surface,Finset.univ_eq_empty,
    sum_empty,and_true]
  exact ⟨bulk_const 0 0 0 _ (Shear.family B u) (fun z => (Shear.rates z B u).1),
    bulk_const 0 0 0 _ (Shear.family B u) (fun z => (Shear.rates z B u).2.1),
    bulk_const 0 0 0 _ (Shear.family B u) (fun z => (Shear.rates z B u).2.2.1)⟩

def pure (b : Body) : Mixture Unit :=
  ⟨fun _ => b,fun _ _ _ => 0,fun _ _ _ => 0⟩

theorem pure_smooth {b : Body} (e : ∀ z, Equations b z 0 0)
    (w : ∀ z, reversible b z = 0) {r : ℝ} (d : ∀ z, viscosity b z = r) :
    Smooth (pure b) := by
  constructor
  · intro z
    have laws : PhaseDrag.Law (fun _ _ : Unit => (0 : ℝ)) :=
      ⟨fun _ _ => rfl,fun _ _ => le_rfl⟩
    refine ⟨laws,laws,fun i => ?_⟩
    have a : resistance (pure b) z i = 0 := by
      funext j
      simp [resistance,PhaseDrag.force,PhaseDrag.lap,pure]
    have c : energySource (pure b) z i = 0 := by
      simp [energySource,pure,PhaseDrag.lap]
    rw [a,c]
    exact e z
  · unfold compression
    simp only [pure,w,sum_const_zero]
    exact continuous_const
  · unfold drag
    simp only [PhaseDrag.heat,pure,zero_mul,sum_const_zero,zero_div]
    exact continuous_const
  · intro i
    unfold loss
    simp only [pure,d,Fintype.sum_unique]
    exact continuous_const

def pair (j : Axis) (D : ℝ) (l r : Body) (c s p : Scalar) : Column Unit 1 :=
  ⟨box j,![tile (pure l) (-1) D,tile (pure r) 0 D],
    fun _ => ⟨c ∘ face j D,s ∘ face j D,p ∘ face j D⟩⟩

theorem cap_integrable {m : Mixture I} (h : Smooth m) (j : Axis) (D : ℝ) (t : X) :
    Integrable (cap (box j) (tile m (-t j.succ) D) t) (plane (box j) (dir (box j))) := by
  let T := tile m (-t j.succ) D
  have a : Differentiable ℝ (field (box j) T (dir (box j))) := by
    intro x
    have h' : ContDiff ℝ 2 (shift (-t j.succ) D) :=
      contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Slot)))
    exact pulled_diff h'.contDiffAt (current_diff (h.system _)) _
  exact (a.continuous.comp (point_cont (box j) t)).integrableOn_Icc

theorem together {l r : Body} {j : Axis} {D : ℝ} {c s p : Scalar}
    (hl : Smooth (pure l)) (hr : Smooth (pure r))
    (hc : Continuous c) (hs : Continuous s) (hp : Continuous p)
    (hj : ∀ x : X, x j.succ = D * x 0 → Joint l r x (unit j) D (c x) (s x) (p x)) :
    Valid (pair j D l r c s p) := by
  constructor
  · intro i
    fin_cases i
    · exact regular hl j (-1) D
    · exact regular hr j 0 D
  · intro i
    have ii : i = 0 := Subsingleton.elim _ _
    subst i
    have a := cap_integrable hl j D 1
    have b := cap_integrable hr j D 0
    simp only [Pi.one_apply,Pi.zero_apply,neg_zero] at a b
    have g := face_cont j D
    refine ⟨?_,a,b,(hc.comp g).integrableOn_Icc,(hs.comp g).integrableOn_Icc,
      (hp.comp g).integrableOn_Icc⟩
    apply Filter.Eventually.of_forall
    intro y
    let x := face j D y
    have onPlane : x j.succ = D * x 0 := by
      have q : point (box j) 0 y j.succ = 0 := Fin.insertNth_apply_same _ _ _
      simp [x,face,warp,shift,basis,q,Pi.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero j))]
    have eq : dot (unit j) (unit j) = 1 := by
      simp [dot,unit,basis,Pi.single_apply]
    have left := matching j D y (pure l) 1
    have right := matching j D y (pure r) 0
    simp only [Pi.one_apply,Pi.zero_apply,neg_zero] at left right
    refine ⟨x,unit j,D,1,fun _ => c x,fun _ => s x,fun _ => p x,one_pos,eq,left,right,
      fun _ => hj _ onPlane,?_,?_,?_⟩ <;> rw [Fintype.sum_unique,one_mul] <;> rfl

theorem positive_integral {Y : Type*} [MeasurableSpace Y] {f : Y → ℝ} {μ : Measure Y}
    (ht : μ Set.univ = 1) (hf : Integrable f μ) (hp : ∀ y, 0 < f y) :
    0 < ∫ y, f y ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun y => (hp y).le) hf]
  have e : Function.support f = Set.univ := Set.eq_univ_of_forall fun y => (hp y).ne'
  rw [e,ht]
  exact zero_lt_one

theorem relax_smooth : Smooth Relax.pair := by
  refine ⟨Relax.solution,?_,?_,?_⟩
  · rw [funext Relax.work]
    exact continuous_const
  · rw [funext Relax.heat]
    fun_prop
  · intro b
    rw [funext (Relax.visc b)]
    exact continuous_const

theorem relaxation :
    Valid (single Relax.pair) ∧ 0 < (ledger (single Relax.pair)).drag := by
  have h := single_valid relax_smooth
  refine ⟨h,?_⟩
  simp only [ledger,one_integral]
  apply positive_integral (cube_total 0) (h.bulk 0).friction
  intro z
  exact mul_pos (show 0 < weight (0 : Axis).succ (shift 0 0) z by rw [unit_weight]; norm_num) (Relax.heat_pos _)

end Kasumi.Coupled.Example
#print axioms Kasumi.Coupled.Example.shift_rate
#print axioms Kasumi.Coupled.Example.unit_weight
#print axioms Kasumi.Coupled.Example.point_cont
#print axioms Kasumi.Coupled.Example.face_cont
#print axioms Kasumi.Coupled.Example.matching
#print axioms Kasumi.Coupled.Example.regular
#print axioms Kasumi.Coupled.Example.single_valid
#print axioms Kasumi.Coupled.Example.cube_total
#print axioms Kasumi.Coupled.Example.plane_total
#print axioms Kasumi.Coupled.Example.bulk_const
#print axioms Kasumi.Coupled.Example.plane_const
#print axioms Kasumi.Coupled.Example.shear_smooth
#print axioms Kasumi.Coupled.Example.one_integral
#print axioms Kasumi.Coupled.Example.shear_column
#print axioms Kasumi.Coupled.Example.pure_smooth
#print axioms Kasumi.Coupled.Example.cap_integrable
#print axioms Kasumi.Coupled.Example.together
#print axioms Kasumi.Coupled.Example.positive_integral
#print axioms Kasumi.Coupled.Example.relax_smooth
#print axioms Kasumi.Coupled.Example.relaxation
