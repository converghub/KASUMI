import ImpactHessianField
import ImpactProxBase

/-! The closed rectangle lies strictly inside a convex open region with
uniform two-sided directional bounds and positive pressure and temperature. -/
noncomputable section
namespace Kasumi.Impact.Envelope
open Set
open scoped Topology

def hessianBox : Set Plane :=
  {p | p 0 ∈ Icc (1 : ℝ) 2 ∧ p 1 ∈ Icc (-1 / 40 : ℝ) (1 / 40)}

def hessianPatch : Set Plane :=
  {p | p 0 ∈ Ioo (99 / 100 : ℝ) (201 / 100) ∧ p 1 ∈ Ioo (-1 / 32 : ℝ) (1 / 32)}

theorem hessian_box_compact : IsCompact hessianBox := by
  let D := Icc (1 : ℝ) 2 ×ˢ Icc (-1 / 40 : ℝ) (1 / 40)
  let e := fun p : ℝ × ℝ => pair p.1 p.2
  have he : Continuous e := by
    have he' : e = fun p : ℝ × ℝ => p.1 • pair 1 0 + p.2 • pair 0 1 :=
      funext fun p => split_pair (e p)
    rw [he']
    exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  have hD : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have h : e '' D = hessianBox := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · exact fun hp => ⟨(p 0, p 1), hp, pair_eta p⟩
  rw [← h]
  exact hD.image he

theorem hessian_box_convex : Convex ℝ hessianBox :=
  ((convex_Icc (1 : ℝ) 2).linear_preimage
    (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).toLinearMap).inter
    ((convex_Icc (-1 / 40 : ℝ) (1 / 40)).linear_preimage
      (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).toLinearMap)

theorem hessian_box_interior : (interior hessianBox).Nonempty := by
  let U : Set Plane := {p | p 0 ∈ Ioo (1 : ℝ) 2 ∧ p 1 ∈ Ioo (-1 / 40 : ℝ) (1 / 40)}
  have ho : IsOpen U :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).continuous)
  have hsub : U ⊆ hessianBox :=
    fun _ hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  exact ⟨pair (3 / 2) 0, interior_maximal hsub ho (by norm_num [U, fst, snd])⟩

theorem hessian_endpoints : pair 1 0 ∈ hessianBox ∧ pair 2 0 ∈ hessianBox := by
  norm_num [hessianBox, fst, snd]

theorem hessian_patch_open : IsOpen hessianPatch :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).continuous)

theorem hessian_patch_convex : Convex ℝ hessianPatch :=
  ((convex_Ioo (99 / 100 : ℝ) (201 / 100)).linear_preimage
    (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).toLinearMap).inter
    ((convex_Ioo (-1 / 32 : ℝ) (1 / 32)).linear_preimage
      (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).toLinearMap)

theorem hessian_box_subset : hessianBox ⊆ hessianPatch := by
  rintro p ⟨⟨hx, hy⟩, ⟨hu, hv⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem hessian_patch_positive : hessianPatch ⊆ positive := by
  intro p hp
  exact lt_trans (by norm_num : (0 : ℝ) < 99 / 100) hp.1.1

theorem hessian_signs {p : Plane} (hp : p ∈ hessianPatch) :
    1 < pval hessianExample p ∧ 1 < tval hessianExample p := by
  rcases hp with ⟨⟨hx, hy⟩, ⟨hu, hv⟩⟩
  simp only [pval, tval, hessian_gradient, fst, snd, hessianDx, hessianDs]
  constructor
  · linarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy), sq_nonneg (p 1)]
  · have h : 0 < 2 - (p 0 - 1) := by linarith
    linarith [mul_pos h (sub_pos.mpr hu)]

theorem hessian_margin {p : Plane} (hp : p ∈ hessianPatch) :
    (9 / 20 - p 1 / 3) ^ 2 < (p 0 / 3 - 1 / 125) * (1 - p 0 / 3 - 1 / 125) := by
  rcases hp with ⟨⟨hx, hy⟩, ⟨hu, hv⟩⟩
  linarith only [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy), mul_pos (sub_pos.mpr hu)
    (sub_pos.mpr hv), hu]

theorem hessian_local_bounds {z v : Plane} {s : ℝ}
    (hp : line z v s ∈ hessianPatch) (hv : v ≠ 0) :
    1 / 125 * ‖v‖ ^ 2 < deriv (deriv (fun a => hessianExample (line z v a))) s ∧
      deriv (deriv (fun a => hessianExample (line z v a))) s < 124 / 125 * ‖v‖ ^ 2 := by
  rw [hessian_second, show (124 : ℝ) / 125 = 1 - 1 / 125 by norm_num]
  exact hessian_form_bounds (by linarith only [hp.1.1]) (by linarith only [hp.1.2])
    (hessian_margin hp) hv

theorem hessian_tight {p : Plane} (hp : p ∈ hessianPatch) :
    TightAt 1 cone hessianExample p := by
  refine ⟨⟨hessian_smooth.contDiffAt, ?_, ?_⟩, ?_⟩
  · obtain ⟨hP, hT⟩ := hessian_signs hp
    unfold pval at hP
    unfold tval at hT
    exact ⟨by linarith, by linarith⟩
  · intro z v s he hv
    subst p
    exact lt_of_le_of_lt (by positivity) (hessian_local_bounds hp hv).1
  · intro z v s he hv
    subst p
    linarith only [(hessian_local_bounds hp hv).2, sq_nonneg ‖v‖]

theorem hessian_neighborhood {p : Plane} (hp : p ∈ hessianBox) :
    ∀ᶠ q in 𝓝 p, TightAt 1 cone hessianExample q := by
  filter_upwards [hessian_patch_open.mem_nhds (hessian_box_subset hp)] with q hq
  exact hessian_tight hq

end Kasumi.Impact.Envelope
#print axioms Kasumi.Impact.Envelope.hessian_box_compact
#print axioms Kasumi.Impact.Envelope.hessian_box_convex
#print axioms Kasumi.Impact.Envelope.hessian_box_interior
#print axioms Kasumi.Impact.Envelope.hessian_endpoints
#print axioms Kasumi.Impact.Envelope.hessian_patch_open
#print axioms Kasumi.Impact.Envelope.hessian_patch_convex
#print axioms Kasumi.Impact.Envelope.hessian_box_subset
#print axioms Kasumi.Impact.Envelope.hessian_patch_positive
#print axioms Kasumi.Impact.Envelope.hessian_signs
#print axioms Kasumi.Impact.Envelope.hessian_margin
#print axioms Kasumi.Impact.Envelope.hessian_local_bounds
#print axioms Kasumi.Impact.Envelope.hessian_tight
#print axioms Kasumi.Impact.Envelope.hessian_neighborhood
