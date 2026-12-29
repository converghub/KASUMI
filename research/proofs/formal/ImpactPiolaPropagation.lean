import ImpactPiolaInvolution

/-! In a smooth region no independent constraint at later times is
needed along a material path. The divergence of each material column,
divided by density, is constant. The force and energy supply are free
to vary. This statement makes no assumption across a discontinuity. -/
noncomputable section
namespace Kasumi.Impact.Piola
open Coupled Finset Filter
open scoped Topology

def ratio (B : Body) (A : Axis) : Scalar :=
  fun z => divergence (column B A) z / B.ρ z

def tangent (B : Body) (z : X) : X := Fin.cases 1 (B.v z)

structure SmoothPoint (B : Body) (A : Axis) (z : X) : Prop where
  equations : ∀ᶠ x in 𝓝 z, ∃ f s, Equations B x f s
  currents : ∀ i k, ContDiffAt ℝ 2 (evolution B i A k) z

variable {B : Body} {A : Axis} {z : X}

theorem column_rate (B : Body) (A : Axis) :
    divergence (column B A) = fun z => ∑ i : Axis, dx i.succ (evolution B i A 0) z := by
  have he (i : Axis) : evolution B i A 0 = fun z => B.ρ z * B.F z i A :=
    funext fun z => evolution_time B z i A
  funext p
  simp only [column_divergence,he]

theorem strong_involution (hc : ∀ i k, ContDiffAt ℝ 2 (evolution B i A k) z) :
    (∑ i : Axis, dx i.succ (divergence (evolution B i A)) z) =
      dx 0 (divergence (column B A)) z := by
  have hs : (∑ i : Axis, ∑ j : Axis,
      dx i.succ (dx j.succ (evolution B i A j.succ)) z) = 0 := by
    refine skew_sum _ fun i j => ?_
    have h : evolution B i A j.succ = fun x => -evolution B j A i.succ x :=
      funext fun x => evolution_skew B x i j A
    have hn (k : Slot) (g : Scalar) : dx k (fun x => -g x) = fun y => -dx k g y := by
      funext y
      simp [dx,fderiv_neg]
    rw [Chart.mixed (hc i j.succ) i.succ j.succ,h,hn,hn]
  have he (i : Axis) : dx i.succ (divergence (evolution B i A)) z =
      dx 0 (dx i.succ (evolution B i A 0)) z +
      ∑ j : Axis, dx i.succ (dx j.succ (evolution B i A j.succ)) z := by
    unfold divergence
    rw [dx_sum (fun k => dx k (evolution B i A k))
      (fun k => Chart.diff_dx (hc i k) k),Fin.sum_univ_succ,
      Chart.mixed (hc i 0) i.succ 0]
  rw [column_rate,dx_sum (fun i : Axis => dx i.succ (evolution B i A 0))
    (fun i => Chart.diff_dx (hc i 0) i.succ)]
  simp only [he,sum_add_distrib,hs,add_zero]

theorem ratio_diff (h : SmoothPoint B A z) : DifferentiableAt ℝ (ratio B A) z := by
  obtain ⟨_,_,he⟩ := h.equations.self_of_nhds
  have hr : DifferentiableAt ℝ B.ρ z := by
    rw [show B.ρ = mass B 0 by funext x; simp [mass]]
    exact he.m 0
  unfold ratio
  rw [column_rate]
  simp only [div_eq_mul_inv]
  exact (DifferentiableAt.sum (u := univ) (fun i _ => Chart.diff_dx (h.currents i 0) i.succ)).mul
    (hr.inv he.density.ne')

theorem constraint_transport (h : SmoothPoint B A z) :
    divergence (fun k x => mass B k x * ratio B A x) z = 0 := by
  have ht : (fun x => mass B 0 x * ratio B A x) =ᶠ[𝓝 z] divergence (column B A) := by
    filter_upwards [h.equations] with x hx
    obtain ⟨_,_,he⟩ := hx
    simp only [mass,Fin.cases_zero,mul_one,ratio,mul_div_cancel₀ _ he.density.ne']
  have hs (i : Axis) : dx i.succ (fun x => mass B i.succ x * ratio B A x) z =
      -dx i.succ (divergence (evolution B i A)) z := by
    have e : (fun x => mass B i.succ x * ratio B A x) =ᶠ[𝓝 z]
        fun x => -divergence (evolution B i A) x := by
      filter_upwards [h.equations] with x hx
      obtain ⟨_,_,he⟩ := hx
      simp only [mass,Fin.cases_succ,evolution_defect he,neg_mul,neg_neg,ratio]
      field_simp [he.density.ne']
      ring
    unfold dx
    rw [e.fderiv_eq,fderiv_neg]
    rfl
  have he : dx 0 (fun x => mass B 0 x * ratio B A x) z =
      dx 0 (divergence (column B A)) z := by unfold dx; rw [ht.fderiv_eq]
  rw [divergence,Fin.sum_univ_succ,he]
  simp only [hs,sum_neg_distrib,strong_involution h.currents,add_neg_cancel]

theorem ratio_rate (h : SmoothPoint B A z) :
    fderiv ℝ (ratio B A) z (tangent B z) = 0 := by
  obtain ⟨_,_,he⟩ := h.equations.self_of_nhds
  have hv : (∑ k, mass B k z • basis k) = B.ρ z • tangent B z := by
    funext j
    simp [sum_apply,basis,Pi.single_apply,mass,tangent]
  have hg (k : Slot) : dx k (fun x => mass B k x * ratio B A x) z =
      mass B k z * dx k (ratio B A) z + ratio B A z * dx k (mass B k) z :=
    Chart.product (he.m k) (ratio_diff h) k
  have hc := constraint_transport h
  have hm : (∑ k, dx k (mass B k) z) = 0 := he.continuity
  simp only [divergence,hg,sum_add_distrib,←mul_sum,hm,mul_zero,add_zero] at hc
  apply mul_left_cancel₀ he.density.ne'
  rw [mul_zero,←smul_eq_mul,←map_smul,←hv,map_sum]
  simpa only [map_smul,smul_eq_mul,dx] using hc

theorem material_constant {γ : ℝ → X} {a e : ℝ}
    (h : ∀ t ∈ Set.uIcc a e, SmoothPoint B A (γ t))
    (hv : ∀ t ∈ Set.uIcc a e, HasDerivAt γ (tangent B (γ t)) t) :
    ratio B A (γ e) = ratio B A (γ a) := by
  have hd (t : ℝ) (ht : t ∈ Set.uIcc a e) : HasDerivAt (ratio B A ∘ γ) 0 t :=
    ((ratio_diff (h t ht)).hasFDerivAt.comp_hasDerivAt t (hv t ht)).congr_deriv
      (ratio_rate (h t ht))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := ratio B A ∘ γ) (f' := fun _ => 0) (a := a) (b := e) hd intervalIntegrable_const
  exact sub_eq_zero.mp (by simpa using he.symm)

theorem propagate {γ : ℝ → X} {a e : ℝ}
    (h : ∀ t ∈ Set.uIcc a e, SmoothPoint B A (γ t))
    (hv : ∀ t ∈ Set.uIcc a e, HasDerivAt γ (tangent B (γ t)) t)
    (ha : divergence (column B A) (γ a) = 0) :
    divergence (column B A) (γ e) = 0 ∧ ∀ i, divergence (evolution B i A) (γ e) = 0 := by
  obtain ⟨_,_,he⟩ := (h e Set.right_mem_uIcc).equations.self_of_nhds
  have hr := material_constant h hv
  rw [ratio,ratio,ha,zero_div,div_eq_zero_iff] at hr
  have hc := hr.resolve_right he.density.ne'
  exact ⟨hc,conservative he A hc⟩

end Kasumi.Impact.Piola
#print axioms Kasumi.Impact.Piola.column_rate
#print axioms Kasumi.Impact.Piola.strong_involution
#print axioms Kasumi.Impact.Piola.ratio_diff
#print axioms Kasumi.Impact.Piola.constraint_transport
#print axioms Kasumi.Impact.Piola.ratio_rate
#print axioms Kasumi.Impact.Piola.material_constant
#print axioms Kasumi.Impact.Piola.propagate
