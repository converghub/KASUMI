import medium_physical
import medium_certificate
import medium_neighborhood

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open EvolveMotion

variable [CompleteSpace H]

/-- Adding nonnegative inertia cannot increase the norm of the response
to a given force. This also applies to differences of forces. -/
theorem inverse_contract {L : Kernel H} {b : Body} (I : Inertia L b) (r : ℝ≥0) (z : H) :
    ‖solveMass (addMass I r) z‖ ≤ ‖solveMass I z‖ := by
  let a := solveMass I z
  let d := solveMass (addMass I r) z
  by_cases hr : (r:ℝ) = 0
  · have hh := inverse_delta I r z
    rw [hr,zero_div,zero_mul] at hh
    exact (congrArg norm (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))))).le
  by_cases hd : d = 0
  · change ‖d‖ ≤ ‖a‖
    rw [hd,norm_zero]
    exact norm_nonneg _
  have he : 0 ≤ bilinear I (a-d) (a-d) :=
    (mul_nonneg I.pos.le (sq_nonneg _)).trans (positive_form I _)
  have h := solve_work (addMass I r) z (a-d)
  rw [shifted] at h
  rw [← op_apply,map_sub (operator I),ContinuousLinearMap.sub_apply,op_apply,op_apply,
    show bilinear I a (a-d) = ⟪z,a-d⟫ from solve_work _ _ _,← h,add_sub_cancel_left] at he
  have hh := nonneg_of_mul_nonneg_right he (lt_of_le_of_ne r.coe_nonneg (Ne.symm hr))
  change 0 ≤ ⟪d,a-d⟫ at hh
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at hh
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hd)
  rw [← pow_two]
  exact (sub_nonneg.mp hh).trans (real_inner_le_norm d a)

def heavier (S : System H) (r : ℝ≥0) : System H := {S with inertia := addMass S.inertia r}

theorem field_shift (S : System H) (r : ℝ≥0) (y : State H) :
    dist (field S y) (field (heavier S r) y) ≤ (r:ℝ)/S.inertia.c * ‖acceleration S y‖ := by
  rw [dist_comm,field,field,Prod.dist_eq,Prod.dist_eq]
  have h := mul_nonneg (div_nonneg r.coe_nonneg S.inertia.pos.le) (norm_nonneg (acceleration S y))
  exact max_le ((dist_self _).le.trans h) (max_le (by
    rw [dist_eq_norm]
    exact inverse_delta S.inertia r _) ((dist_self _).le.trans h))

theorem shifted_lip {S : System H} {K : ℝ≥0} {V : Set (State H)}
    (h : LipschitzOnWith K (field S) V) (r : ℝ≥0) :
    LipschitzOnWith K (field (heavier S r)) V := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  refine le_trans ?_ (h.dist_le_mul x hx y hy)
  simp only [field,Prod.dist_eq]
  refine max_le_max le_rfl (max_le_max ?_ le_rfl)
  simp only [dist_eq_norm,acceleration,← map_sub]
  exact inverse_contract S.inertia r _

theorem bound_scale (K T D r : ℝ) :
    gronwallBound 0 K (r*D) T = r * gronwallBound 0 K D T := by
  by_cases hk : K = 0
  · rw [hk,gronwallBound_K0,gronwallBound_K0]
    ring
  · rw [gronwallBound_of_K_ne_0 hk,gronwallBound_of_K_ne_0 hk]
    ring

/-- Every compact regular time interval of the unperturbed solution
persists, with simultaneous first-order control of every state component. -/
theorem trajectory_limit [FiniteDimensional ℝ H] {S : System H} {q v : H}
    {T : ℝ} {y : ℝ → State H} (hT : 0 ≤ T) (hy : Weak S q v T y) :
    ∃ C > (0:ℝ), ∃ ρ > (0:ℝ), ∀ r : ℝ≥0, (r:ℝ) ≤ ρ →
      ∃ x, Weak (heavier S r) q v T x ∧
        ∀ t ∈ Icc 0 T, dist (x t) (y t) ≤ C * (r:ℝ) := by
  have hp := weak_iff.mp hy
  have hc : ContinuousOn y (Icc 0 T) := fun t ht =>
    (hp.2 t ht).2.continuousAt.continuousWithinAt
  obtain ⟨R,K,V,hR,hV,hl,hs⟩ := compact_lip (isCompact_Icc.image_of_continuousOn hc)
    (open_valid S) (image_subset_iff.mpr fun t ht => (hp.2 t ht).1) (field_lip S)
  have ha : ContinuousOn (fun t => acceleration S (y t)) (Icc 0 T) :=
    fun t ht => ((field_lip S _ (hp.2 t ht).1).at_continuous.comp_continuousWithinAt
      (hc t ht)).snd.fst
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  let D := max 1 M / S.inertia.c
  have hD : 0 < D := div_pos (lt_max_of_lt_left one_pos) S.inertia.pos
  let C := max 1 (gronwallBound 0 K D T)
  have hC : 0 < C := lt_max_of_lt_left one_pos
  refine ⟨C,hC,R/C,div_pos hR hC,fun r hr => ?_⟩
  have hb : gronwallBound 0 K (r*D) T ≤ C * r := by
    rw [bound_scale,mul_comm C]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) r.coe_nonneg
  have he : Approx (fun _ => field (heavier S r)) 0 T y (fun s => field S (y s)) (r*D) := by
    refine ⟨hc,fun t ht => (hp.2 t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt,fun t ht => ?_⟩
    refine (field_shift S r (y t)).trans ?_
    rw [show (r:ℝ)*D = (r:ℝ)/S.inertia.c * max 1 M by unfold D; ring]
    exact mul_le_mul_of_nonneg_left ((hm t (Ico_subset_Icc_self ht)).trans (le_max_right _ _))
      (div_nonneg r.coe_nonneg S.inertia.pos.le)
  have bd := tube_bound (le_refl (0:ℝ)) (mul_nonneg r.coe_nonneg hD.le) hb
  obtain ⟨x,hx,hd⟩ := tube_path hT hR (shifted_lip hl r) he
    (fun t ht => hs _ (mem_image_of_mem y ht))
    (x₀:=start q v) (δ:=0) (by rw [hp.1,dist_self])
    (fun t ht => (bd t ht).trans ((le_div_iff₀' hC).mp hr))
  exact ⟨x,weak_iff.mpr ⟨hx.1,fun t ht => ⟨hV (hx.2 t ht).1,(hx.2 t ht).2⟩⟩,
    fun t ht => (hd t ht).trans (bd t ht)⟩

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.inverse_contract
#print axioms Kasumi.FreeBoundary.Medium.field_shift
#print axioms Kasumi.FreeBoundary.Medium.shifted_lip
#print axioms Kasumi.FreeBoundary.Medium.bound_scale
#print axioms Kasumi.FreeBoundary.Medium.trajectory_limit
