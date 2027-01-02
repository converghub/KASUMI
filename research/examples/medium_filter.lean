import medium_dual
import medium_mach

/-! Removal of the extra Hilbert mass. Only the approximation of the
acceleration by ordinary mass images is used to control the bias. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : Kernel H) (b : Body)

def penalized (r : ℝ) (hr : 0 < r) : Inertia L b where
  weight := r
  nonneg := hr.le
  c := r
  pos := hr
  lower v := by
    rw [real_inner_self_eq_norm_sq]
    linarith only [mass_lower L b v]

variable [CompleteSpace H]

def filtered (r : ℝ) (hr : 0 < r) : H →L[ℝ] H :=
  (solveMass (penalized L b r hr)).comp (gram L b)

theorem penalized_eq (r : ℝ) (hr : 0 < r) (z : H) :
    gram L b (solveMass (penalized L b r hr) z) + r • solveMass (penalized L b r hr) z = z := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_add_left,gram_inner,ordinary_integral,real_inner_smul_left,add_comm,
    ← solve_work (penalized L b r hr) z,mass_formula]
  rfl

/-- Both the filtered acceleration and its bias are nonexpansive. -/
theorem filtered_energy (r : ℝ) (hr : 0 < r) (a : H) :
    ‖filtered L b r hr a‖^2 + ‖a - filtered L b r hr a‖^2 ≤ ‖a‖^2 := by
  let v := filtered L b r hr a
  have he : gram L b (a-v) = r • v := by
    rw [map_sub,sub_eq_iff_eq_add',eq_comm]
    exact penalized_eq L b r hr (gram L b a)
  have hn : 0 ≤ ⟪gram L b (a-v),a-v⟫ := by
    rw [gram_inner,ordinary_form,real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (mass_lower L b _)
  rw [he,real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm a v] at hn
  change ‖v‖^2 + ‖a-v‖^2 ≤ _
  rw [norm_sub_sq_real]
  linarith only [nonneg_of_mul_nonneg_right hn hr]

theorem filtered_norm (r : ℝ) (hr : 0 < r) (a : H) : ‖filtered L b r hr a‖ ≤ ‖a‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (filtered_energy L b r hr a)

theorem filtered_contract (r : ℝ) (hr : 0 < r) : LipschitzWith 1 (filtered L b r hr) := by
  apply LipschitzWith.of_dist_le_mul
  intro a u
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← map_sub]
  exact filtered_norm L b r hr _

theorem filtered_source (r : ℝ) (hr : 0 < r) (u : H) :
    gram L b u - filtered L b r hr (gram L b u) = r • filtered L b r hr u := by
  apply sub_eq_iff_eq_add'.mpr
  change _ = solveMass (penalized L b r hr) (gram L b (gram L b u)) +
    r • solveMass (penalized L b r hr) (gram L b u)
  rw [← map_smul,← map_add]
  apply solve_unique
  intro w
  rw [mass_formula,inner_add_left,gram_inner L b (gram L b u) w,ordinary_integral,real_inner_smul_left,add_comm]
  rfl

theorem filtered_error (r : ℝ) (hr : 0 < r) (a u : H) :
    dist (filtered L b r hr a) a ≤ ‖a - gram L b u‖ + r * ‖u‖ := by
  let P := filtered L b r hr
  let d := a - gram L b u
  have hd : ‖d - P d‖ ≤ ‖d‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (filtered_energy L b r hr d)
  have he : a - P a = d - P d + r • P u := by
    rw [← filtered_source L b r hr u]
    unfold d
    rw [map_sub]
    unfold P
    abel
  rw [dist_comm,dist_eq_norm,he]
  refine (norm_add_le _ _).trans (add_le_add hd ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left (filtered_norm L b r hr u) hr.le

theorem filtered_compact (hv : Visible L b) {K : Set H} (hk : IsCompact K)
    {ε : ℝ} (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (r : ℝ) (hr : 0 < r), r ≤ ρ →
      ∀ a ∈ K, dist (filtered L b r hr a) a ≤ ε := by
  let U (n : ℝ) := ⋃ (u : H) (_ : ‖u‖ ≤ n), Metric.ball (gram L b u) (ε/2)
  have ho (n : ℝ) : IsOpen (U n) :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hc : K ⊆ ⋃ n, U n := by
    intro a _
    obtain ⟨u, hu⟩ := Metric.denseRange_iff.mp (gram_dense L b hv) a (ε/2) (half_pos he)
    exact mem_iUnion.mpr ⟨‖u‖,mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨le_rfl,hu⟩⟩⟩
  have hm : Monotone U := by
    intro n m hnm a ha
    obtain ⟨u,h⟩ := mem_iUnion.mp ha
    obtain ⟨hu,hd⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu.trans hnm,hd⟩⟩
  obtain ⟨n,hn⟩ := hk.elim_directed_cover U ho hc (directed_of_isDirected_le (fun _ _ h => hm h))
  have hp : 0 < max 1 n := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨(ε/2) / max 1 n,div_pos (half_pos he) hp,fun r hr hrn a ha => ?_⟩
  obtain ⟨u,h⟩ := mem_iUnion.mp (hn ha)
  obtain ⟨hu,hd⟩ := mem_iUnion.mp h
  have hd' := Metric.mem_ball.mp hd
  rw [dist_eq_norm] at hd'
  refine (filtered_error L b r hr a u).trans ?_
  have hru := (mul_le_mul_of_nonneg_left (hu.trans (le_max_right 1 n)) hr.le).trans
    ((le_div_iff₀ hp).mp hrn)
  linarith only [hd',hru]

theorem penalized_test (r : ℝ) (hr : 0 < r) (z w : H) :
    |⟪z,w⟫| ≤ ‖solveMass (penalized L b r hr) z‖ * (‖gram L b w‖ + r * ‖w‖) := by
  let u := solveMass (penalized L b r hr) z
  have he : ⟪z,w⟫ = ⟪u,gram L b w + r • w⟫ := by
    have hu : gram L b u + r • u = z := penalized_eq L b r hr z
    rw [← hu,inner_add_left,gram_inner,← gram_flip,inner_add_right,
      real_inner_smul_left,real_inner_smul_right]
  rw [he]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hr] using norm_add_le (gram L b w) (r • w)

/-- For a load outside the range the regularized solutions eventually
exceed every prescribed norm. A single violating test gives the threshold. -/
theorem penalized_escape (hv : Visible L b) (z : H) {C : ℝ} (hc : 0 ≤ C)
    (hne : ¬ ∃ a : H, gram L b a = z ∧ ‖a‖ ≤ C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (r : ℝ) (hr : 0 < r), r ≤ ρ →
      C < ‖solveMass (penalized L b r hr) z‖ := by
  have h := mt (dominated_load L b hv z hc).mp hne
  push_neg at h
  obtain ⟨w, hw⟩ := h
  have hp : 0 < C * ‖w‖ + 1 := by positivity
  refine ⟨(|⟪z,w⟫| - C * ‖gram L b w‖) / (C * ‖w‖ + 1),div_pos (sub_pos.mpr hw) hp,
    fun r hr hrρ => ?_⟩
  by_contra! hle
  have htest := (penalized_test L b r hr z w).trans
    (mul_le_mul_of_nonneg_right hle (by positivity))
  linarith only [hr,htest,(le_div_iff₀ hp).mp hrρ]

theorem penalized_bound_iff (hv : Visible L b) (z : H) {C : ℝ} (hc : 0 ≤ C) :
    (∀ (r : ℝ) (hr : 0 < r), ‖solveMass (penalized L b r hr) z‖ ≤ C) ↔
      ∃ a : H, gram L b a = z ∧ ‖a‖ ≤ C := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨ρ,hρ,hs⟩ := penalized_escape L b hv z hc hne
    exact not_le_of_gt (hs ρ hρ le_rfl) (h ρ hρ)
  · rintro ⟨a,rfl,ha⟩ r hr
    exact (filtered_norm L b r hr a).trans ha

/-- Stability under force error together with the approximation bias.
The comparison acceleration need not solve the measured equation. -/
theorem penalized_error (r : ℝ) (hr : 0 < r) (z a u : H) :
    dist (solveMass (penalized L b r hr) z) a ≤
      ‖z - gram L b a‖ / r + (‖a - gram L b u‖ + r * ‖u‖) := by
  refine (dist_triangle _ (filtered L b r hr a) _).trans
    (add_le_add ?_ (filtered_error L b r hr a u))
  rw [dist_eq_norm,filtered,ContinuousLinearMap.comp_apply,← map_sub]
  exact solve_bound (penalized L b r hr) _

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.penalized_eq
#print axioms Kasumi.FreeBoundary.Medium.filtered_energy
#print axioms Kasumi.FreeBoundary.Medium.filtered_norm
#print axioms Kasumi.FreeBoundary.Medium.filtered_contract
#print axioms Kasumi.FreeBoundary.Medium.filtered_source
#print axioms Kasumi.FreeBoundary.Medium.filtered_error
#print axioms Kasumi.FreeBoundary.Medium.filtered_compact
#print axioms Kasumi.FreeBoundary.Medium.penalized_test
#print axioms Kasumi.FreeBoundary.Medium.penalized_escape
#print axioms Kasumi.FreeBoundary.Medium.penalized_bound_iff
#print axioms Kasumi.FreeBoundary.Medium.penalized_error
