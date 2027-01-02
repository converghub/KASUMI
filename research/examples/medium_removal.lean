import medium_source
import medium_limit
import medium_filter

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable [CompleteSpace H] {S : System H} (A : Lift S)

def regularize (S : System H) (r : ℝ) (hr : 0 < r) : System H :=
  {S with inertia := penalized S.L S.b r hr}

theorem regularized_field (r : ℝ) (hr : 0 < r) {y : State H} (hy : y ∈ valid S) :
    field (regularize S r hr) y =
      (y.2.1,filtered S.L S.b r hr (A.accel y),changes S y.2.1 y.2.2) := by
  rw [filtered,ContinuousLinearMap.comp_apply,A.source y hy]
  rfl

theorem regularized_lip {K : ℝ≥0} {U : Set (State H)} (hu : U ⊆ valid S)
    (hl : LipschitzOnWith K (drift A) U) (r : ℝ) (hr : 0 < r) :
    LipschitzOnWith K (field (regularize S r hr)) U := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  refine le_trans ?_ (hl.dist_le_mul x hx y hy)
  rw [regularized_field A r hr (hu hx),regularized_field A r hr (hu hy)]
  simp only [drift,Prod.dist_eq]
  have h := (filtered_contract S.L S.b r hr).dist_le_mul (A.accel x) (A.accel y)
  rw [NNReal.coe_one,one_mul] at h
  exact max_le_max le_rfl (max_le_max h le_rfl)

variable {q v : H} {T : ℝ} {y : ℝ → State H}
include A

/-- Positive added masses converge along compact time intervals for the
ordinary equation. The admissible interval is preserved. -/
theorem remove_inertia (hT : 0 ≤ T) (hy : OrdinaryMotion S q v T y) :
    ∃ C > (0:ℝ), ∀ ε : ℝ, 0 < ε → ∃ ρ > (0:ℝ),
      ∀ (r : ℝ) (hr : 0 < r), r ≤ ρ →
        ∃ x, Weak (regularize S r hr) q v T x ∧
          ∀ t ∈ Icc 0 T, Enclosed S (x t) (y t) C ε := by
  have hp := (ordinary_path_iff A).mp hy
  have hc : ContinuousOn y (Icc 0 T) := fun t ht =>
    (hp.2 t ht).2.continuousAt.continuousWithinAt
  obtain ⟨R,K,V,hR,hV,hl,hs⟩ := compact_lip (isCompact_Icc.image_of_continuousOn hc)
    (open_valid S) (image_subset_iff.mpr fun t ht => (hp.2 t ht).1) (drift_lip A)
  have ha : ContinuousOn (fun t => A.accel (y t)) (Icc 0 T) :=
    fun t ht => (A.regular _ (hp.2 t ht).1).at_continuous.comp_continuousWithinAt (hc t ht)
  obtain ⟨C,hC⟩ := bound_exists S.L S.b.compact
  refine ⟨C,hC.1,fun ε he => ?_⟩
  let D := max 1 (gronwallBound 0 K 1 T)
  have hD : 0 < D := lt_max_of_lt_left one_pos
  let η := min R ε / D
  have hn : 0 < η := div_pos (lt_min hR he) hD
  obtain ⟨ρ,hρ,hu⟩ := filtered_compact S.L S.b A.visible
    (isCompact_Icc.image_of_continuousOn ha) hn
  refine ⟨ρ,hρ,fun r hr hr' => ?_⟩
  have hb : gronwallBound 0 K η T ≤ min R ε := by
    calc
      _ = η * gronwallBound 0 K 1 T := by simpa only [mul_one] using bound_scale K T 1 η
      _ ≤ η * D := mul_le_mul_of_nonneg_left (le_max_right _ _) hn.le
      _ = _ := div_mul_cancel₀ _ hD.ne'
  have hd : EvolveMotion.Approx (fun _ => field (regularize S r hr)) 0 T y
      (fun s => drift A (y s)) η := by
    refine ⟨hc,fun t ht => (hp.2 t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt,fun t ht => ?_⟩
    have ht' := Ico_subset_Icc_self ht
    rw [dist_comm,regularized_field A r hr (hp.2 t ht').1,drift,Prod.dist_eq,Prod.dist_eq]
    exact max_le ((dist_self _).le.trans hn.le) (max_le
      (hu r hr hr' _ (mem_image_of_mem _ ht')) ((dist_self _).le.trans hn.le))
  have bd := tube_bound (le_refl (0:ℝ)) hn.le hb
  obtain ⟨x,hx,hx'⟩ := tube_path hT hR (regularized_lip A hV hl r hr) hd
    (fun t ht => hs _ (mem_image_of_mem y ht))
    (x₀:=start q v) (δ:=0) (by rw [hp.1,dist_self])
    (fun t ht => (bd t ht).trans (min_le_left _ _))
  exact ⟨x,weak_iff.mpr ⟨hx.1,fun t ht => ⟨hV (hx.2 t ht).1,(hx.2 t ht).2⟩⟩,
    fun t ht => all_labels hC ((hx' t ht).trans ((bd t ht).trans (min_le_right _ _)))⟩

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.regularized_field
#print axioms Kasumi.FreeBoundary.Medium.regularized_lip
#print axioms Kasumi.FreeBoundary.Medium.remove_inertia
