import bath_heat

/-! Strict production of every channel from the same packet. Witnesses
for both relaxation densities and both contact powers are taken from
the characteristic bounds, without numerical data. -/
noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory Kasumi.Antiplane Kasumi.Release

variable {d : Branch} {β : ℝ} {u : Flow} {A : ℝ → ℝ}

theorem box_strict {F : Field} (hc : Box 0 1 1 F)
    (hn : ∀ t ∈ slab, ∀ x ∈ slab, 0 ≤ F t x)
    {s y : ℝ} (hs : s ∈ slab) (hy : y ∈ slab) (hp : 0 < F s y) :
    0 < volumeWork 0 1 1 F := by
  let G : Field := fun t x => F (clip t) (clip x)
  have c : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have cg : Continuous (Function.uncurry G) :=
    hc.comp_continuous ((c.comp continuous_fst).prodMk (c.comp continuous_snd))
      (fun z => ⟨clipped z.1,clipped z.2⟩)
  have he (x : ℝ) (hx : x ∈ slab) : clip x = x := by
    rw [clip,min_eq_right hx.2,max_eq_right hx.1]
  have hh : Continuous (fun t => ∫ x in (0:ℝ)..1, G t x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous cg continuous_const
  have hd : ContinuousOn (fun t => ∫ x in (0:ℝ)..1, F t x) slab := by
    apply hh.continuousOn.congr
    intro t ht
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    simp only [G,he t ht,he x hx]
  exact intervalIntegral.integral_pos zero_lt_one hd
    (fun t ht => intervalIntegral.integral_nonneg zero_le_one (hn t (Ioc_subset_Icc_self ht)))
    ⟨s,hs,intervalIntegral.integral_pos zero_lt_one (slice hc hs)
      (fun x hx => hn s hs x (Ioc_subset_Icc_self hx)) ⟨y,hy,hp⟩⟩

theorem exit_gaps (hβ : β ∈ slab) (h : PacketRun d β A u) :
    3/8 ≤ u 3 (1/2) 1 - u 0 (1/2) 1 ∧ 3/8 ≤ u 2 (1/2) 1 - u 5 (1/2) 1 ∧
    3/16 < u 4 (1/2) 0 - u 5 (1/2) 1 := by
  have ht : (1/2:ℝ) ∈ slab := by norm_num [slab]
  have ha (i : Idx) := abs_le.mp (foot hβ h i ht (x := 1) (by norm_num))
  have e₀ := (ha 0).2
  have e₂ := (ha 2).1
  have e₃ := (ha 3).1
  have e₅ := (ha 5).2
  change u 0 (1/2) 1 - 0 ≤ 1/2/8 at e₀
  change -(1/2/8) ≤ u 2 (1/2) 1 - pulse (1-1/2) at e₂
  change -(1/2/8) ≤ u 3 (1/2) 1 - pulse (1-1/2) at e₃
  change u 5 (1/2) 1 - 0 ≤ 1/2/8 at e₅
  norm_num [pulse] at e₀ e₂ e₃ e₅
  have hg : 3/8 ≤ u 2 (1/2) 1 - u 5 (1/2) 1 := by linarith only [e₂,e₅]
  refine ⟨by linarith only [e₀,e₃],hg,?_⟩
  rw [h.solves.boundary _ ht 4]
  change 3/16 < turn (mix d) (u 5 (1/2) 1) (u 2 (1/2) 1) - u 5 (1/2) 1
  unfold turn
  linarith only [mul_le_mul_of_nonneg_left hg (mix_range d).1,(mix_interval d).1]

theorem water_gap (hβ : β ∈ slab) (h : PacketRun d β A u) :
    7/16 ≤ u 3 (1/4) (3/4) - u 2 (1/4) (1/4) := by
  have ht : (1/4:ℝ) ∈ slab := by norm_num [slab]
  have h₂ := (abs_le.mp (foot hβ h 2 ht (x := 1/4) (by norm_num))).2
  have h₃ := (abs_le.mp (foot hβ h 3 ht (x := 3/4) (by norm_num))).1
  change u 2 (1/4) (1/4) - pulse (1/4-1/4) ≤ 1/4/8 at h₂
  change -(1/4/8) ≤ u 3 (1/4) (3/4) - pulse (3/4-1/4) at h₃
  norm_num [pulse] at h₂ h₃
  linarith only [h₂,h₃]


theorem all_positive (hβ : β ∈ slab) (h : PacketRun d β A u) :
    0 < shockInput d 1 ∧ 0 < dragH u 1 ∧ 0 < fluidH (rateK β A packet u) u 1 ∧
    0 < solidH (rateK β A packet u) u 1 ∧ 0 < slipH (mix d) u 1 := by
  obtain ⟨hd,hi,hs⟩ := exit_gaps hβ h
  have hw := water_gap hβ h
  have h₁ : (1:ℝ) ∈ slab := ⟨zero_le_one,le_rfl⟩
  have h₂ : (1/2:ℝ) ∈ slab := by norm_num [slab]
  have h₄ : (1/4:ℝ) ∈ slab := by norm_num [slab]
  have hv (i : Idx) := face_cont h.solves i h₁ h₁
  have hk (t : ℝ) : 0 < rateK β A packet u t :=
    lt_of_lt_of_le (by norm_num) (rate_window hβ A packet u t).1
  have hn (i : Idx) : ∀ t ∈ slab, ∀ x ∈ slab, 0 ≤ bulk (rateK β A packet u) u i t x :=
    fun t _ x _ => mul_nonneg (hk t).le (sq_nonneg _)
  have hm : 0 < mix d*(1-mix d) := mul_pos (by linarith only [(mix_interval d).1])
    (sub_pos.mpr (mix_interval d).2)
  refine ⟨shockInput_pos d zero_lt_one,?_,?_,?_,?_⟩
  · refine intervalIntegral.integral_pos zero_lt_one
      ((((hv 0).sub (hv 3)).pow 2).div_const 4) (fun _ _ => div_nonneg (sq_nonneg _) (by norm_num))
      ⟨1/2,h₂,?_⟩
    change 0 < (u 0 (1/2) 1 - u 3 (1/2) 1)^2/4
    exact div_pos (sq_pos_of_ne_zero (by linarith only [hd])) (by norm_num)
  · refine add_pos_of_nonneg_of_pos (positive_work zero_le_one zero_le_one (hn 0))
      (box_strict (bulk_cont h.solves 2 h₁) (hn 2) h₄ h₄ ?_)
    change 0 < rateK β A packet u (1/4)*(u 2 (1/4) (1/4)-u 3 (1/4) (1-1/4))^2
    rw [show (1:ℝ)-1/4 = 3/4 by norm_num]
    exact mul_pos (hk _) (sq_pos_of_ne_zero (by linarith only [hw]))
  · refine box_strict (bulk_cont h.solves 4 h₁) (hn 4) h₂ (show (0:ℝ) ∈ slab from ⟨le_rfl,zero_le_one⟩) ?_
    change 0 < rateK β A packet u (1/2)*(u 4 (1/2) 0-u 5 (1/2) (1-0))^2
    rw [sub_zero]
    exact mul_pos (hk _) (sq_pos_of_ne_zero (by linarith only [hs]))
  · refine intervalIntegral.integral_pos zero_lt_one
      (continuousOn_const.mul (((hv 2).sub (hv 5)).pow 2))
      (fun _ _ => mul_nonneg hm.le (sq_nonneg _)) ⟨1/2,h₂,?_⟩
    change 0 < mix d*(1-mix d)*(u 2 (1/2) 1-u 5 (1/2) 1)^2
    exact mul_pos hm (sq_pos_of_ne_zero (by linarith only [hi]))

end Kasumi.Bath
end
#print axioms Kasumi.Bath.box_strict
#print axioms Kasumi.Bath.exit_gaps
#print axioms Kasumi.Bath.water_gap
#print axioms Kasumi.Bath.all_positive
