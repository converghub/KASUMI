import ImpactCylinderRimBounds

/-! Energy and mass floors for every finite number of bounded frames.
Attaining the mass floor forces the inclusion of the rest frame. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

variable {n : ℕ} {V : Fin n → Vec} {E P M a : ℝ}

theorem limits_energy (h : Width V E P M) : 1 ≤ E := by
  have hk := (h (1,0,0) (fun i => by simp [evaluate,dot])).energy
  simpa using hk

theorem radial_bound (h : Width V E P M) (hV : Capped V a)
    (δ : ℝ) (hδ : δ < 3*a^2) (hs : ∀ i, δ ≤ sqv (V i)) :
    4/(3*a^2-δ) ≤ M := by
  let t := 4/(3*a^2-δ)
  have hd := sub_pos.mpr hδ
  have ht : 0 < t := div_pos (by norm_num) hd
  have he : (3*a^2-δ)*t = 4 := mul_div_cancel₀ _ hd.ne'
  refine (le_abs_self t).trans (h (-1-δ*t/2,0,t) ?_).mass
  intro i
  change |-1 - δ*t/2 + sqv (V i)/2*t + dot (V i) 0| ≤ 1
  rw [show dot (V i) 0 = 0 by simp [dot],abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right (hs i) ht.le]
  linarith [mul_le_mul_of_nonneg_right (hV i) ht.le]

theorem limits_mass (ha : 0 < a) (h : Width V E P M) (hV : Capped V a) :
    4/(3*a^2) ≤ M := by
  simpa using radial_bound h hV 0 (by positivity) fun i => sqv_nonneg (V i)

theorem has_center [Nonempty (Fin n)] (h : Width V E P M)
    (hV : Capped V a) (hm : M ≤ 4/(3*a^2)) : ∃ i, V i = 0 := by
  by_contra! hn
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun j => sqv (V j))
    Finset.univ_nonempty
  have ht := sqv_pos (hn i)
  have hd : sqv (V i)/2 < 3*a^2 := by linarith [hV i]
  have hh := radial_bound h hV _ hd (fun j => by linarith [hi j (Finset.mem_univ _)])
  have hf := (div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 4) (sub_pos.mpr hd)
    (sub_lt_self _ (half_pos ht)))
  exact not_le_of_gt hf (hh.trans hm)

theorem arbitrary_scale {u K : ℝ} (h : ∀ t : ℝ, t*u ≤ K) : u = 0 := by
  by_contra hn
  have hc := h ((K+1)/u)
  rw [div_mul_cancel₀ _ hn] at hc
  linarith

theorem measured_injective (h : Width V E P M) : Function.Injective (measurements V) := by
  intro x y he
  let z := x-y
  have hz : measurements V z = 0 := by rw [show z = x-y by rfl,map_sub,he,sub_self]
  have hk (t : ℝ) : Limits (t • z) E P M := by
    apply h
    intro i
    rw [evaluate_scale,show evaluate z (V i) = 0 from congrFun hz i,mul_zero,abs_zero]
    exact zero_le_one
  apply sub_eq_zero.mp
  change z = 0
  refine Prod.ext (arbitrary_scale (K := E) (fun t => (le_abs_self _).trans (hk t).energy))
    (Prod.ext ?_ (arbitrary_scale (K := M) (fun t => (le_abs_self _).trans (hk t).mass)))
  apply sqv_zero.mp
  exact arbitrary_scale (K := P^2 + sqv z.2.1) fun t => by
    have hp := (hk t).momentum
    change sqv (t • z.2.1) ≤ _ at hp
    rw [sqv_scale] at hp
    nlinarith [mul_nonneg (sq_nonneg (t-1)) (sqv_nonneg z.2.1),sqv_nonneg z.2.1]

theorem measured_surjective {U : Fin 5 → Vec} (h : Width U E P M) :
    Function.Surjective (measurements U) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp
  · exact measured_injective h
  simp [Rows,Vec,Axis,Module.finrank_prod]

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.limits_energy
#print axioms Kasumi.Impact.Atlas.Cylinder.radial_bound
#print axioms Kasumi.Impact.Atlas.Cylinder.limits_mass
#print axioms Kasumi.Impact.Atlas.Cylinder.has_center
#print axioms Kasumi.Impact.Atlas.Cylinder.arbitrary_scale
#print axioms Kasumi.Impact.Atlas.Cylinder.measured_injective
#print axioms Kasumi.Impact.Atlas.Cylinder.measured_surjective
