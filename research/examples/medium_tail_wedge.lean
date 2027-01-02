import medium_tail_axial

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open scoped RealInnerProductSpace NNReal Topology

/-- At a zero reached in the closure, patch control forces a set of
zeros of strictly positive volume. -/
theorem patch_zero_mass {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : Kernel H} {b : Body} (h : PatchControl L b)
    {a : H} (ha : a ∈ closure (Good L b.region)) {p : Vec} (hp : p ∈ b.region)
    (hz : vol L a p = 0) : 0 < b.vol.real {y | vol L a y = 0} := by
  obtain ⟨D,hD,C,_,hh⟩ := h p hp
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp ha
  have hlim (y : Vec) : Tendsto (fun n => vol L (f n) y) atTop (𝓝 (vol L a y)) := by
    have he : Continuous (fun q => vol L q y) :=
      (smooth_vol L).continuous.comp (f:=fun q => (q,y)) (continuous_id.prodMk continuous_const)
    exact (he.tendsto _).comp ht
  have he : univ =ᵐ[b.vol.restrict D] {y | vol L a y = 0} := by
    filter_upwards [ae_restrict_of_ae b.vol_inside,
      ae_all_iff.mpr (fun n => hh _ (hf n))] with y hy he
    have hu := le_of_tendsto_of_tendsto (hlim y) ((hlim p).const_mul C)
      (Eventually.of_forall he)
    rw [hz,mul_zero] at hu
    have hl := ge_of_tendsto (hlim y) (Eventually.of_forall fun n => (hf n y hy).le)
    exact propext ⟨fun _ => le_antisymm hu hl,fun _ => mem_univ y⟩
  rw [← measureReal_restrict_apply_univ,measureReal_congr he] at hD
  apply hD.trans_le
  rw [measureReal_def,measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)

theorem patch_levels {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : Kernel H} {b : Body} (h : PatchControl L b) : LevelControl L b := by
  intro a ha p hp hz
  have hd := patch_zero_mass h ha hp hz
  refine ⟨_,hd,fun s hs => ⟨min s 1,⟨lt_min hs one_pos,min_le_left ..⟩,?_⟩⟩
  refine (mul_le_of_le_one_right hd.le (min_le_right ..)).trans (measureReal_mono ?_)
  exact fun y hy => (show vol L a y = 0 from hy).le.trans (le_min hs.le zero_le_one)

def wedge : Kernel ℝ where
  e i x := if i = 0 then (x 0)^2 / 2 else 0
  smooth i := by
    by_cases hi : i = 0
    · simp only [if_pos hi]
      exact ((contDiff_apply ℝ ℝ (0:Axis)).pow 2).div_const 2
    · simp only [if_neg hi]
      exact contDiff_const

theorem wedge_basis (x : Vec) (i j : Axis) :
    basis wedge x i j = if i = 0 ∧ j = 0 then x 0 else 0 := by
  by_cases hi : i = 0
  · have hf : HasDerivAt (fun s : ℝ => s^2 / 2) (x 0) (x 0) := by
      simpa using ((hasDerivAt_id' (x 0)).pow 2).div_const 2
    have hd := hf.hasFDerivAt.comp (f:=fun y : Vec => y 0) x
      (hasFDerivAt_apply (𝕜:=ℝ) 0 x)
    rw [basis,show wedge.e i = (fun s : ℝ => s^2 / 2) ∘ (fun y : Vec => y 0) by
      funext y; simp [wedge,hi],hd.fderiv]
    by_cases hj : j = 0 <;> simp [hi,hj,Ne.symm,Pi.single_apply]
  · simp [basis,wedge,hi]

theorem wedge_volume (q : ℝ) (x : Vec) : vol wedge q x = 1 + q * x 0 := by
  simp [vol,jac,Matrix.det_fin_three,matrix,eye,grad,wedge_basis,RCLike.inner_apply]

theorem wedge_axial (b : Body) : Axial wedge b := by
  intro q x _ y _ he
  rw [wedge_volume,wedge_volume,he]

variable {b : Body} (hc : b.region = Icc (fun _ => (-1:ℝ)) (fun _ => 1))

include hc in
theorem wedge_good : Good wedge b.region = Ioo (-1:ℝ) 1 := by
  ext q
  rw [hc]
  have h : (fun _ : Axis => (-1:ℝ)) ≤ (fun _ => 1) := fun _ => by norm_num
  constructor
  · intro hq
    have hl := hq _ (left_mem_Icc.mpr h)
    have hr := hq _ (right_mem_Icc.mpr h)
    rw [wedge_volume] at hl hr
    exact ⟨by linarith,by linarith⟩
  · intro hq x hx
    rw [wedge_volume]
    have hu : |q| < 1 := abs_lt.mpr hq
    have hl : |x 0| ≤ 1 := abs_le.mpr ⟨hx.1 _,hx.2 _⟩
    have he : |q * x 0| < 1 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) hl) hu
    linarith [(abs_lt.mp he).1]

/-- The quadratic placement has a turning point outside the reference
body for nonzero q. Inversion is asserted only on the body. -/
theorem wedge_inj {q : ℝ} (hq : q ∈ Good wedge b.region) :
    InjOn (place wedge q) b.region := by
  intro x hx y hy he
  have hp := add_pos (hq x hx) (hq y hy)
  have h0 := congrFun he 0
  simp [place,displ,wedge,RCLike.inner_apply] at h0
  have heq : x 0 - y 0 = 0 := by
    apply (mul_eq_zero.mp (show (x 0 - y 0) * (vol wedge q x + vol wedge q y) = 0 by
      rw [wedge_volume,wedge_volume]; linear_combination 2 * h0)).resolve_right hp.ne'
  funext i
  have hi := congrFun he i
  simp only [place,Pi.add_apply,displ,wedge,sub_eq_zero.mp heq] at hi
  exact add_right_cancel hi

include hc in
theorem wedge_strict : LevelControl wedge b ∧ ¬ PatchControl wedge b := by
  refine ⟨axial_levels hc (wedge_axial _),?_⟩
  intro h
  have ha : (1:ℝ) ∈ closure (Good wedge b.region) := by
    rw [wedge_good hc,closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]
    exact right_mem_Icc.mpr (by norm_num)
  have hp : (fun _ : Axis => (-1:ℝ)) ∈ b.region :=
    hc.symm.subset (left_mem_Icc.mpr (fun _ => by norm_num))
  have hm := patch_zero_mass h ha hp (by rw [wedge_volume];norm_num)
  have hz : b.vol {y | vol wedge 1 y = 0} = 0 := by
    apply measure_mono_null (t:={x : Vec | x 0 = -1})
    · intro y hy
      change vol wedge 1 y = 0 at hy
      rw [wedge_volume] at hy
      show y 0 = -1
      linarith
    · exact le_zero_iff.mp ((Measure.restrict_le_self _).trans_eq
        (Measure.pi_hyperplane (fun _ : Axis => (volume : Measure ℝ)) 0 (-1:ℝ)))
  simp [measureReal_def,hz] at hm

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.patch_zero_mass
#print axioms Kasumi.FreeBoundary.Medium.Tail.patch_levels
#print axioms Kasumi.FreeBoundary.Medium.Tail.wedge_basis
#print axioms Kasumi.FreeBoundary.Medium.Tail.wedge_volume
#print axioms Kasumi.FreeBoundary.Medium.Tail.wedge_axial
#print axioms Kasumi.FreeBoundary.Medium.Tail.wedge_good
#print axioms Kasumi.FreeBoundary.Medium.Tail.wedge_inj
#print axioms Kasumi.FreeBoundary.Medium.Tail.wedge_strict
