import ImpactRimEntropyLaw

/-! A compact nonnegative test can be squeezed onto a graph while
preserving its trace exactly. This separates the sign of a continuous
jump from the background volume production. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rim
open Coupled MeasureTheory Set Filter PhaseAffine
open Crossing (Profile)
open Curved (shock)
open Rail (Rig plane sideState layers air top slipFace)

open scoped Topology
variable (g : Graph) (n : ℕ)

def squeeze (x : X) := 1 - Real.smoothTransition (scale n * (level g x)^2)

theorem squeeze_nonneg (x : X) : 0 ≤ squeeze g n x :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem squeeze_mask : Mask (squeeze g n) := by
  refine ⟨contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul ((level_smooth g).pow 2))),fun x => ?_⟩
  rw [abs_of_nonneg (squeeze_nonneg _ _ _)]
  exact sub_le_self _ (Real.smoothTransition.nonneg _)

theorem squeeze_face (y : Vec) : squeeze g n (face g y) = 1 := by
  simp [squeeze,level_face]

variable {b φ : Scalar}

theorem squeeze_volume (hb : Nice b) (hp : Test φ) :
    Tendsto (fun k => volumeTerm b (squeeze g k * φ)) atTop (𝓝 0) := by
  have hi := volume_able hb (nice hp.smooth.continuous) hp.cpt
  have he : (0 : ℝ) = ∫ _ : X, (0 : ℝ) := by simp
  rw [he]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖b x * φ x‖) ?_ hi.norm ?_ ?_
  · exact fun k => (hb.meas.mul ((squeeze_mask g k).smooth.continuous.measurable.mul
      hp.smooth.continuous.measurable)).aestronglyMeasurable
  · refine fun k => Eventually.of_forall fun x => ?_
    rw [Pi.mul_apply,mul_left_comm,norm_mul,Real.norm_eq_abs (squeeze _ _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((squeeze_mask g k).bound x)
  filter_upwards [full g] with x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [(scale_lim.atTop_mul_const (sq_pos_of_ne_zero hx)).eventually
    (eventually_ge_atTop 1)] with k hk
  simp only [Pi.mul_apply,squeeze,Real.smoothTransition.one_of_one_le hk,sub_self,
    zero_mul,mul_zero]

variable {A : Set X} {H : Scalar}

theorem detect_area (hb : Nice b)
    (h : ∀ ψ, Test ψ → 0 ≤ ψ → tsupport ψ ⊆ A →
      0 ≤ volumeTerm b ψ + area g (H ∘ face g) ψ)
    (hp : Test φ) (hn : 0 ≤ φ) (hs : tsupport φ ⊆ A) :
    0 ≤ area g (H ∘ face g) φ := by
  have ht := (squeeze_volume g hb hp).add_const (area g (H ∘ face g) φ)
  rw [zero_add] at ht
  apply ge_of_tendsto' ht
  intro k
  have he := h (squeeze g k * φ) (mask_probe hp hn (squeeze_mask g k)).1
    (fun x => mul_nonneg (squeeze_nonneg _ _ _) (hn x)) (tsupport_mul_subset_right.trans hs)
  simpa only [area,Pi.mul_apply,squeeze_face,one_mul] using he

theorem detect_jump (ha : IsOpen A) (hb : Nice b) (hh : Continuous H)
    (h : ∀ ψ, Test ψ → 0 ≤ ψ → tsupport ψ ⊆ A →
      0 ≤ volumeTerm b ψ + area g (H ∘ face g) ψ)
    (y : Vec) (hy : face g y ∈ A) : 0 ≤ H (face g y) := by
  by_contra! hn
  have ho : IsOpen (A ∩ {x | H x < 0}) := ha.inter (isOpen_lt hh continuous_const)
  obtain ⟨χ,hχ,hs,he⟩ := local_plateau ho isCompact_singleton (singleton_subset_iff.mpr
    (show face g y ∈ A ∩ {x | H x < 0} from ⟨hy,hn⟩))
  have hp : Test (χ * χ) := ⟨hχ.smooth.mul hχ.smooth,hχ.cpt.mul_left⟩
  have h0 : 0 ≤ χ * χ := fun _ => mul_self_nonneg _
  have h₁ := detect_area g hb h hp h0
    (tsupport_mul_subset_left.trans (hs.trans inter_subset_left))
  have hc := hh.comp (face_cont g)
  have hi := area_able g (nice hc) (nice hp.smooth.continuous) hp.cpt
  have ht : 0 < -area g (H ∘ face g) (χ * χ) := by
    rw [area,←integral_neg]
    apply integral_pos_of_integrable_nonneg_nonzero (x := y)
      (hc.mul (hp.smooth.continuous.comp (face_cont g))).neg hi.neg
    · intro z
      by_cases hz : χ (face g z) = 0
      · simp [hz]
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (le_of_lt (hs (subset_tsupport χ hz)).2) (h0 _))
    simp [he _ (mem_singleton _),hn.ne]
  exact (not_lt.mpr h₁) (neg_pos.mp ht)

end Kasumi.Impact.Atlas.Rim
#print axioms Kasumi.Impact.Atlas.Rim.squeeze_nonneg
#print axioms Kasumi.Impact.Atlas.Rim.squeeze_mask
#print axioms Kasumi.Impact.Atlas.Rim.squeeze_face
#print axioms Kasumi.Impact.Atlas.Rim.squeeze_volume
#print axioms Kasumi.Impact.Atlas.Rim.detect_area
#print axioms Kasumi.Impact.Atlas.Rim.detect_jump
