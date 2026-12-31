import ImpactCylinderRimUniform

/-! A finite, directly checkable design criterion. Given k above the
drag threshold, the inverse has sup amplification at most max(1+2/p,k).
The front row remains exact through the approximation. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface


def allowance (p k : ℝ) := (k-dragFloor p)/(dragFloor p*k)

variable (c : Rim.Arc) {p k ε : ℝ} (hp : 0 < p)

theorem allowance_pos (hp : 0 < p) (hk : dragFloor p < k) : 0 < allowance p k :=
  div_pos (sub_pos.mpr hk) (mul_pos (drag_floor_pos hp) ((drag_floor_pos hp).trans hk))

theorem absorb_allowance (hp : 0 < p) (hk : dragFloor p < k) {M : ℝ}
    (h : M ≤ dragFloor p * (ε + allowance p k*M)) : M ≤ k*ε := by
  have hd := drag_floor_pos hp
  have hk' := hd.trans hk
  have he : M - dragFloor p * (ε + allowance p k*M) = (dragFloor p / k) * (M-k*ε) := by
    unfold allowance
    field_simp
    ring
  have hh := sub_nonpos.mpr h
  rw [he] at hh
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh (div_pos hd hk'))

theorem exact_front_bound (n : ℕ) (x : Channels)
    (h : ∀ j, |lensDesign c (cutDesign hp n) x j| ≤ ε) :
    |x 0| ≤ (1+2/p)*ε := by
  have h₀ := h 0
  have h₁ := h 1
  rw [exact_flat c hp n x _ (.inl rfl)] at h₀
  rw [exact_flat c hp n x _ (.inr rfl)] at h₁
  have he : x 0 = ((p+1)*idealSignal p x 0 - idealSignal p x 1)/p := by
    simp [idealSignal,rawTotal]
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (add_pos hp one_pos)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₀ (by positivity)) h₁).trans_eq ?_
  field_simp
  ring

theorem finite_bound (hk : dragFloor p < k) {n : ℕ}
    (hn : closeRows (lensDesign c (cutDesign hp n)) (idealOperator p) (allowance p k))
    (x : Channels) (h : ∀ j, |lensDesign c (cutDesign hp n) x j| ≤ ε) (i : Fin 5) :
    |x i| ≤ max (1+2/p) k * ε := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|) Finset.univ_nonempty
  have hm (l) : |x l| ≤ |x j| := hj l (Finset.mem_univ _)
  have hε := (abs_nonneg _).trans (h 0)
  refine (hm i).trans ?_
  by_cases he : j = 0
  · subst j
    exact (exact_front_bound c hp n x h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)
  have ht (l) : |idealSignal p x l| ≤ ε + allowance p k*|x j| := by
    have hl : |lensDesign c (cutDesign hp n) x l - idealSignal p x l| ≤ allowance p k * |x j| :=
      uniform_rows hn x hm l
    have hh := abs_sub_abs_le_abs_sub (idealSignal p x l) (lensDesign c (cutDesign hp n) x l)
    rw [abs_sub_comm] at hl
    linarith only [hh,h l,hl]
  have hr := (ideal_stability hp j x ht).trans
    (mul_le_mul_of_nonneg_right (row_dominated hp j he) (by
      have ha := allowance_pos hp hk
      positivity))
  exact (absorb_allowance hp hk hr).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.allowance_pos
#print axioms Kasumi.Impact.Atlas.Cylinder.absorb_allowance
#print axioms Kasumi.Impact.Atlas.Cylinder.exact_front_bound
#print axioms Kasumi.Impact.Atlas.Cylinder.finite_bound
