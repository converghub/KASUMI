import medium_duo_law

/-! Quantitative cumulative heat from acceleration bounds on a whole
time interval. The four readings need no prescribed sign. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material Set
open scoped RealInnerProductSpace

theorem shock_floor {r : ℝ} (hr : 0 ≤ r) : r^3 / 4 ≤ Reaction.heat r := by
  have hm := Reaction.mach_one hr
  have hd : 0 ≤ (Reaction.mach r)^2 - 1 := by nlinarith
  have hh : (Reaction.mach r)^2 - 1 = 3*r*Reaction.mach r/2 := by
    linarith only [Reaction.mach_eq r]
  rw [Reaction.heat,Reaction.push,max_eq_left hr,hh,le_div_iff₀ (by positivity)]
  linarith only [mul_nonneg hd (pow_nonneg hr 3)]

theorem accrual {T t : ℝ} {f g df dg : ℝ → ℝ} (ht : t ∈ Icc 0 T)
    (hf : ∀ s ∈ Icc 0 T, HasDerivAt f (df s) s)
    (hg : ∀ s ∈ Icc 0 T, HasDerivAt g (dg s) s)
    (hz : f 0 = g 0) (h : ∀ s ∈ Icc 0 T, df s ≤ dg s) : f t ≤ g t := by
  have he := grows (T:=T) (f:=fun s => g s - f s) (d:=fun s => dg s - df s)
    (fun s hs => ⟨(hg s hs).sub (hf s hs),sub_nonneg.mpr (h s hs)⟩)
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simpa [hz] using he

variable (I : Inertia duoKernel lake) {x : ℝ → State Duo} {T : ℝ}

theorem speed_sample (hx : Weak (twin I) (vec2 0 1) 0 T x) (w : Duo)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ s ∈ Icc 0 T, readout w (x t).2.1 = readout w (acceleration (twin I) (x s)) * t := by
  have hz : (x 0).2.1 = 0 := by rw [hx.1]; rfl
  rcases ht.1.eq_or_lt with he|hp
  · subst t
    exact ⟨0,ht,by simp [hz,readout]⟩
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun u => ⟪w,(x u).2.1⟫) ⟪w,acceleration (twin I) (x s)⟫ s := by
    have hv : HasDerivAt (fun u => (x u).2.1) (acceleration (twin I) (x s)) s :=
      first_rate (second_rate ((weak_iff.mp hx).2 s ⟨hs.1,hs.2.trans ht.2⟩).2)
    exact (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt s hv
  obtain ⟨s,hs,h⟩ := exists_hasDerivAt_eq_slope (fun u => ⟪w,(x u).2.1⟫)
    (fun u => ⟪w,acceleration (twin I) (x u)⟫) hp
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => hd u (Ioo_subset_Icc_self hu))
  rw [hz,inner_zero_right,sub_zero,sub_zero,eq_div_iff hp.ne',readout_eq,readout_eq] at h
  exact ⟨s,⟨hs.1.le,hs.2.le.trans ht.2⟩,h.symm⟩

/-- A lower acceleration bound for each reading gives a cubic floor for
its loss. Directed compression gives a quartic floor for shock heat. -/
theorem five_floors (hx : Weak (twin I) (vec2 0 1) 0 T x) (k : Fin 4 → ℝ)
    (hk : ∀ i, 0 ≤ k i)
    (ha : ∀ t ∈ Icc 0 T, ∀ i, k i ≤ |readout (channel i) (acceleration (twin I) (x t))|)
    (he : ∀ t ∈ Icc 0 T, readout (vec2 1 2) (acceleration (twin I) (x t)) ≤ -(k 1)) :
    ∀ t ∈ Icc 0 T, (∀ i, (k i)^2*t^3/3 ≤ (x t).2.2.1 i) ∧
      (k 1)^3*t^4/16 ≤ (x t).2.2.2.1 := by
  intro t ht
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) :=
    ((weak_iff.mp hx).2 s hs).2.congr_deriv (twin_field I (x s))
  constructor
  · intro i
    refine accrual ht (f:=fun s => (k i)^2*s^3/3) (df:=fun s => (k i*s)^2)
      (g:=fun s => (x s).2.2.1 i) (dg:=fun s => (1 + max (heat (x s).2.2) 0) *
        (readout (channel i) (x s).2.1)^2) (fun s _ => ?_)
      (fun s hs => hasDerivAt_pi.mp (first_rate (second_rate (second_rate (hd s hs)))) i)
      (by simp [hx.1,start]) ?_
    · refine (((hasDerivAt_pow 3 s).const_mul ((k i)^2)).div_const 3).congr_deriv ?_
      norm_num
      ring
    · intro s hs
      obtain ⟨u,hu,huv⟩ := speed_sample I hx (channel i) hs
      refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _)
        (le_add_of_nonneg_right (le_max_right _ _)))
      rw [huv,sq_le_sq,abs_of_nonneg (mul_nonneg (hk i) hs.1),abs_mul,abs_of_nonneg hs.1]
      exact mul_le_mul_of_nonneg_right (ha u hu i) hs.1
  · refine accrual ht (f:=fun s => (k 1)^3*s^4/16) (df:=fun s => (k 1*s)^3/4)
      (g:=fun s => (x s).2.2.2.1)
      (dg:=fun s => Reaction.heat (-readout (vec2 1 2) (x s).2.1))
      (fun s _ => ?_)
      (fun s hs => first_rate (second_rate (second_rate (second_rate (hd s hs)))))
      (by simp [hx.1,start]) ?_
    · refine (((hasDerivAt_pow 4 s).const_mul ((k 1)^3)).div_const 16).congr_deriv ?_
      norm_num
      ring
    · intro s hs
      obtain ⟨u,hu,huv⟩ := speed_sample I hx (vec2 1 2) hs
      have hc : k 1*s ≤ -readout (vec2 1 2) (x s).2.1 := by
        rw [huv,← neg_mul]
        exact mul_le_mul_of_nonneg_right (le_neg.mpr (he u hu)) hs.1
      have hn := mul_nonneg (hk 1) hs.1
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hn hc 3)
        (by norm_num : (0:ℝ) ≤ 4)).trans (shock_floor (hn.trans hc))

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.shock_floor
#print axioms Kasumi.FreeBoundary.Medium.accrual
#print axioms Kasumi.FreeBoundary.Medium.speed_sample
#print axioms Kasumi.FreeBoundary.Medium.five_floors
