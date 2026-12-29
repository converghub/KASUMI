import CoupledProbe

/-! Complementary sound-speed profiles. Reflecting an antisymmetric
perturbation of a flat profile preserves the integrals while permitting
an arbitrary vorticity at the middle station. -/
noncomputable section
namespace Kasumi.Coupled.Mirror
open Finset MeasureTheory Chart Seam Balance Example Coexist
open Crossing (Profile Params branch up down heat flat curlZ)

def mid : ℝ := 1/2
def μ : Measure Vec := plane (box 0) (dir (box 0))

theorem reflection : MeasurePreserving (fun y : Vec => 1-y) μ μ := by
  have neg : MeasurePreserving (fun x : ℝ => -x) := by
    refine ⟨measurable_id.neg,?_⟩
    simpa using Real.map_volume_mul_left (show (-1:ℝ) ≠ 0 by norm_num)
  have one : MeasurePreserving (fun x : ℝ => 1-x) := by
    simpa only [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_left volume (1:ℝ)).comp neg
  have pi : MeasurePreserving (fun y : Vec => 1-y) :=
    measurePreserving_pi (fun _ : Axis => (volume : Measure ℝ))
      (fun _ => (volume : Measure ℝ)) (f := fun _ x => 1-x) (fun _ => one)
  have pre : (fun y : Vec => 1-y) ⁻¹' Set.Icc 0 1 = Set.Icc 0 1 := by
    ext y
    simp only [Set.mem_preimage,Set.mem_Icc,sub_nonneg,sub_le_self_iff,and_comm]
  have r := pi.restrict_preimage (measurableSet_Icc (a := 0) (b := 1))
  rw [pre] at r
  exact r

theorem mirrored {a : Vec → ℝ} {q : ℝ} (h : Continuous a)
    (e : ∀ y, a y + a (1-y) = 2*q) :
    area (box 0) a = q := by
  have i : Integrable a μ := h.integrableOn_Icc
  have j : Integrable (fun y => a (1-y)) μ :=
    (reflection.integrable_comp h.aestronglyMeasurable).mpr i
  have k : (∫ y, a (1-y) ∂μ) = ∫ y, a y ∂μ :=
    reflection.integral_comp (MeasurableEquiv.subLeft (1 : Vec)).measurableEmbedding a
  have b : (∫ y, a y + a (1-y) ∂μ) = 2*q := by
    simp_rw [e]
    exact plane_const _ _
  rw [integral_add i j,k] at b
  change (∫ y, a y ∂μ) = q
  linarith only [b]

theorem transverse (y : Vec) : face 0 0 y 2 = y 1 := by
  simp [face,shift,warp]
  exact Fin.insertNth_apply_succAbove (α := fun _ : Slot => ℝ)
    (1 : Slot) 0 y (1 : Axis)

theorem antisymmetric (S : Finset ℝ) (w ε : ℝ) (h : 0 < ε) :
    ∃ f : Profile, deriv f.u mid = w ∧ (∀ y, f.u y + f.u (1-y) = 2) ∧
      (∀ y ∈ insert mid S, f.u y = 1) ∧ ∀ y, |f.u y-1| < ε := by
  let T := insert mid S
  obtain ⟨g,hd,hg,hb⟩ := Crossing.arbitrary_slope (T ∪ T.image (fun y => 1-y))
    mid w (min 1 ε) (lt_min one_pos h)
  let u := fun y => 1 + (g.u y - g.u (1-y))/2
  have a (y : ℝ) : |u y-1| < min 1 ε := by
    have b := abs_lt.mp (hb y)
    have c := abs_lt.mp (hb (1-y))
    unfold u
    rw [abs_lt]
    constructor <;> linarith only [b,c]
  have pos (y : ℝ) : 0 < u y := by
    have e := (abs_lt.mp (a y)).1
    linarith only [e,min_le_left (1:ℝ) ε]
  have reg : ContDiff ℝ 2 u :=
    contDiff_const.add ((g.smooth.sub (g.smooth.comp
      (contDiff_const.sub contDiff_id))).div_const _)
  have d : HasDerivAt g.u w mid := by
    rw [←hd]
    exact ((g.smooth.differentiable (by norm_num)) _).hasDerivAt
  have j : HasDerivAt g.u w (1-mid) := by
    rw [show 1-mid=mid by unfold mid; ring]
    exact d
  have k : HasDerivAt u w mid := by
    apply (((d.sub (j.comp mid ((hasDerivAt_id' mid).const_sub (1:ℝ)))).div_const 2).const_add
      (1:ℝ)).congr_deriv
    ring
  refine ⟨⟨u,reg,pos⟩,k.deriv,?_,?_,fun y => (a y).trans_le (min_le_right _ _)⟩
  · intro y
    change u y + u (1-y) = 2
    unfold u
    rw [sub_sub_cancel]
    ring
  · intro y hy
    change u y = 1
    unfold u
    rw [hg y (mem_insert_of_mem (mem_union_left _ hy)),
      hg (1-y) (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hy)))]
    ring

def primitive : Current := fun k x => if k = 0 then 1 - Real.exp (-2*x 0) else 0

theorem primitive_diff (x : X) (k : Slot) : DifferentiableAt ℝ (primitive k) x := by
  unfold primitive
  by_cases h : k = 0
  · simp only [h,if_true]
    fun_prop
  · simp only [h,if_false]
    exact differentiableAt_const _

theorem primitive_rate : divergence primitive = drag Relax.pair := by
  funext x
  have a : dx 0 (primitive 0) x = 2 * Real.exp (-2 * x 0) := by
    apply (along (primitive_diff x 0) 0).unique
    simp only [primitive,ray,basis,if_true,Pi.add_apply,Pi.smul_apply,
      Pi.single_eq_same,smul_eq_mul,mul_one]
    apply (((((hasDerivAt_id' (0:ℝ)).const_add (x 0)).const_mul
      (-2:ℝ)).exp).const_sub 1).congr_deriv
    simp [mul_comm]
  have b (k : Axis) : dx k.succ (primitive k.succ) x = 0 := by
    unfold primitive
    simp [dx]
  rw [divergence,Fin.sum_univ_succ,a,Relax.heat]
  simp only [b,sum_const_zero,add_zero]

theorem accumulated : (∫ x, drag Relax.pair x ∂cube (box 0)) = 1 - Real.exp (-2) := by
  have a : Integrable (divergence primitive) (cube (box 0)) := by
    rw [primitive_rate]
    exact relax_smooth.heat.integrableOn_Icc
  have b (k : Slot) (hk : k ≠ 0) (t : X) : flux (box 0) primitive k t = 0 := by
    simp [flux,edge,primitive,hk]
  have c (t : X) : flux (box 0) primitive 0 t = 1 - Real.exp (-2*t 0) := by
    simp [flux,plane,edge,primitive,box,Measure.real,Real.volume_Icc_pi]
  have d : wall (box 0) primitive = 0 := by
    apply sum_eq_zero
    intro k hk
    have h := (mem_erase.mp (mem_erase.mp hk).2).1
    rw [b k h,b k h,sub_zero]
  rw [←primitive_rate,gauss _ _ (fun x _ k => primitive_diff x k) a,d,c,c,
    b _ (show dir (box 0) ≠ 0 from Fin.succ_ne_zero _),
    b _ (show dir (box 0) ≠ 0 from Fin.succ_ne_zero _)]
  simp [box]

theorem bulk_drag (f : Profile) (p : Params) (B u : ℝ) :
    (result f p B u).drag = 2 * (1 - Real.exp (-2)) := by
  have e (s : Bool) (d : ℝ) :
      amount (box 0) (tile (side f p B u s) d 0) (drag (side f p B u s)) =
        1 - Real.exp (-2) := by
    have a : weighted (box 0) (tile (side f p B u s) d 0) (drag (side f p B u s)) =
        drag Relax.pair := by
      funext x
      have t : (warp (0:Axis).succ (shift d 0) x) 0 = x 0 := by
        simp [warp,shift,basis]
      change weight (0:Axis).succ (shift d 0) x *
        drag (side f p B u s) (warp (0:Axis).succ (shift d 0) x) = _
      rw [unit_weight,one_mul,(rates f p B u s _).2.2,Relax.heat,t,Relax.heat]
    rw [amount,a,accumulated]
  change integrate (column f p B u) drag = _
  rw [integrate,Fin.sum_univ_two,two_mul]
  exact congrArg₂ (· + ·) (e false (-1)) (e true 0)

def amounts (p : Params) (B u : ℝ) : Fin 5 → ℝ :=
  ![Crossing.heatFactor p,2 * (1 - Real.exp (-2)),2 * (1+u),2 * (B-u),1]

theorem exact_five {f : Profile} (p : Params) (B u : ℝ)
    (hf : ∀ y, f.u y + f.u (1-y) = 2) :
    heats (result f p B u) = amounts p B u := by
  funext i
  fin_cases i
  · change surface (column f p B u) Surface.shock = Crossing.heatFactor p
    rw [surface,Fin.sum_univ_one]
    apply mirrored ((Crossing.heat_continuous f p 0).comp (face_cont 0 0))
    intro y
    simp only [Function.comp_apply,Crossing.heat_formula,transverse,Pi.sub_apply,
      Pi.one_apply,←mul_add,hf]
    ring
  · exact bulk_drag f p B u
  · exact (volumes f p B u).1
  · exact (volumes f p B u).2
  · exact (surfaces f p B u).2

/-- The same vector of five positive integrals and the same exact local
heat on any finite set of transverse stations allow arbitrary incident
vorticity, even under a prescribed uniform tolerance everywhere else. -/
theorem invisible (p : Params) {B u : ℝ} (hu : u ∈ Set.Ioo 0 B)
    (S : Finset ℝ) (ω ε : ℝ) (h : 0 < ε) :
    ∃ f : Profile, Valid (column f p B u) ∧ Closed (result f p B u) ∧
      (∀ i, 0 < heats (result f p B u) i) ∧
      heats (result f p B u) = heats (result flat p B u) ∧
      (∀ x : X, x 2 = mid → curlZ (branch f p (up p) 0) x = ω) ∧
      (∀ x : X, x 2 ∈ insert mid S → heat f p 0 x = heat flat p 0 x) ∧
      ∀ x, |heat f p 0 x - heat flat p 0 x| < ε := by
  have a := Crossing.factor_pos p
  obtain ⟨f,d,t,b,c⟩ := antisymmetric S (ω / -p.M) (ε / Crossing.heatFactor p) (div_pos h a)
  obtain ⟨ok,cl,pos⟩ := all_positive f p hu
  refine ⟨f,ok,cl,pos,?_,?_,?_,?_⟩
  · rw [exact_five p B u t,exact_five (f := flat) p B u (fun _ => by norm_num [flat])]
  · intro x hx
    rw [Crossing.curl_formula,hx,d,show (up p).a = p.M from rfl]
    exact mul_div_cancel₀ _ (neg_ne_zero.mpr (zero_lt_one.trans p.incident).ne')
  · intro x hx
    rw [Crossing.heat_formula,Crossing.heat_formula,b _ hx]
    rfl
  · intro x
    rw [Crossing.heat_formula,Crossing.heat_formula,←mul_sub,abs_mul,abs_of_pos a]
    exact (lt_div_iff₀' a).mp (c (x 2))

end Kasumi.Coupled.Mirror
#print axioms Kasumi.Coupled.Mirror.reflection
#print axioms Kasumi.Coupled.Mirror.mirrored
#print axioms Kasumi.Coupled.Mirror.transverse
#print axioms Kasumi.Coupled.Mirror.antisymmetric
#print axioms Kasumi.Coupled.Mirror.primitive_diff
#print axioms Kasumi.Coupled.Mirror.primitive_rate
#print axioms Kasumi.Coupled.Mirror.accumulated
#print axioms Kasumi.Coupled.Mirror.bulk_drag
#print axioms Kasumi.Coupled.Mirror.exact_five
#print axioms Kasumi.Coupled.Mirror.invisible
