import ImpactCylinderRimFlux

/-! A fixed plane realizes every signed row vector. The divergence is
computed against every compact test, including those missing the plane. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open Flow

def bare : Empty → Surface.Layer (State Unit) := Empty.elim
def gain (φ : Scalar) := ∫ y, φ (face Resolved.wall y)
def realization (l r : Gas) := gasFlux l - gasFlux r

theorem trial_defect (l r : Gas) {φ : Scalar} (hφ : Test φ) (q : Qty)
    (hq : q = .mass ∨ (∃ j, q = .impulse j) ∨ q = .energy) :
    totalDefect (trialPair l r) bare φ q =
      gain φ * (trialThrough l (face Resolved.wall 0) q -
        trialThrough r (face Resolved.wall 0) q) := by
  have hd (g : Gas) : density (summed q) (idealState g) = 0 := by
    funext x
    have hg := conservative (trial_inside g x)
    rcases hq with rfl|⟨j,rfl⟩|rfl
    · exact hg.2.2
    · exact hg.1 j
    exact hg.2.1
  have he (g : Gas) (y : Vec) :
      normal (summed q) Resolved.wall (idealState g) (face Resolved.wall y) =
        trialThrough g (face Resolved.wall 0) q := by
    have h := trial_trace g (face Resolved.wall y)
    have k := trial_trace g (face Resolved.wall 0)
    rcases hq with rfl|⟨j,rfl⟩|rfl
    · exact h.2.2.trans k.2.2.symm
    · exact (h.2.1 j).trans (k.2.1 j).symm
    exact h.1.trans k.1.symm
  have hw := (global_weak (summed_smooth (trial_regular l r).2.1 q)).equation φ hφ
  simp only [trialPair,account,splice,hd,volumeTerm,Pi.zero_apply,zero_mul,integral_zero,zero_add,
    area,Function.comp_apply,jump,meet,point,near,he,integral_const_mul] at hw
  simp [totalDefect,trialPair,gain]
  linarith

theorem trial_rows (l r : Gas) {φ : Scalar} (hφ : Test φ) :
    testRows (trialPair l r) bare φ = gain φ • realization l r := by
  have he := trial_defect l r hφ
  have hl := trial_trace l (face Resolved.wall 0)
  have hr := trial_trace r (face Resolved.wall 0)
  refine Prod.ext ((he .energy (.inr (.inr rfl))).trans ?_) (Prod.ext (funext fun i =>
    (he (.impulse i) (.inr (.inl ⟨i,rfl⟩))).trans ?_) ((he .mass (.inl rfl)).trans ?_))
  · rw [hl.1,hr.1]; rfl
  · rw [hl.2.1,hr.2.1]; rfl
  rw [hl.2.2,hr.2.2]; rfl

theorem trial_reading (l r : Gas) {φ : Scalar} (hφ : Test φ) (v : Vec) :
    energyOnly (trialPair l r) bare φ v = gain φ * evaluate (realization l r) v := by
  obtain ⟨hp,hc,_⟩ := trial_regular l r
  rw [frame_quadratic hp hc hφ,trial_rows l r hφ,evaluate_scale]

theorem normalized_test : ∃ φ, Test φ ∧ 0 ≤ φ ∧ gain φ = 1 := by
  obtain ⟨ψ,hψ,_,he⟩ := local_plateau isOpen_univ
    (isCompact_singleton (x := face Resolved.wall 0)) (subset_univ _)
  let χ := ψ*ψ
  have hc : Test χ := ⟨hψ.smooth.mul hψ.smooth,hψ.cpt.mul_left⟩
  have hn : 0 ≤ χ := fun x => mul_self_nonneg _
  have hp : 0 < gain χ := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := 0)
      (hc.smooth.continuous.comp (face_cont Resolved.wall))
      ((nice (hc.smooth.continuous.comp (face_cont Resolved.wall))).integrable
        (face_support _ hc.cpt)) (fun y => hn _) ?_
    simp [Function.comp,χ,he _ (mem_singleton _)]
  refine ⟨(fun _ => (gain χ)⁻¹) * χ,⟨contDiff_const.mul hc.smooth,hc.cpt.mul_left⟩,
    fun x => mul_nonneg (inv_nonneg.mpr hp.le) (hn x),?_⟩
  simp only [gain,Pi.mul_apply,integral_const_mul]
  exact inv_mul_cancel₀ hp.ne'

theorem trial_iff (l r : Gas) :
    Conserves (trialPair l r) bare univ ↔ realization l r = 0 := by
  rw [zero_tests_iff]
  constructor
  · intro h
    obtain ⟨φ,hφ,_,he⟩ := normalized_test
    have k := h φ hφ (subset_univ _)
    rwa [trial_rows l r hφ,he,one_smul] at k
  intro h φ hφ _
  rw [trial_rows l r hφ,h,smul_zero]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.trial_defect
#print axioms Kasumi.Impact.Atlas.Cylinder.trial_rows
#print axioms Kasumi.Impact.Atlas.Cylinder.trial_reading
#print axioms Kasumi.Impact.Atlas.Cylinder.normalized_test
#print axioms Kasumi.Impact.Atlas.Cylinder.trial_iff
