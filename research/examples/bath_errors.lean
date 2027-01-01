import bath_heat

/-! The comparison field need not solve any transport equation.
Uniform enclosures on its rays and on its relaxation rate bound the
four transverse heating integrals separately. -/
noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory Kasumi.Antiplane

variable {b e : ℝ} {k l : ℝ → ℝ} {u v : Flow}

theorem jump_square_error (hu : Controlled u 1) (hv : Controlled v 1) (he : Near u v e)
    (i j : Idx) {t x y : ℝ} (ht : t ∈ slab) (hx : x ∈ slab) (hy : y ∈ slab) :
    |(u i t x-u j t y)^2-(v i t x-v j t y)^2| ≤ 8*e := by
  have hf := (abs_sub _ _).trans (add_le_add (hu i t ht x hx) (hu j t ht y hy))
  have hg := (abs_sub _ _).trans (add_le_add (hv i t ht x hx) (hv j t ht y hy))
  have ha := (abs_add_le _ _).trans (add_le_add hf hg)
  have hd : |(u i t x-u j t y)-(v i t x-v j t y)| ≤ e+e := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (he i t ht x hx) (he j t ht y hy))
  rw [sq_sub_sq,abs_mul]
  linarith only [mul_le_mul ha hd (abs_nonneg _) (by norm_num)]

theorem layer_error (h : Transport b k u) (hc : ∀ i, Box 0 1 1 (v i))
    (hl : ContinuousOn l slab) (hk : ∀ t ∈ slab, |k t| ≤ 1/16)
    (hr : ∀ t ∈ slab, |k t-l t| ≤ 3*e/16)
    (hu : Controlled u 1) (hv : Controlled v 1) (he : Near u v e) (i : Idx) :
    |volumeWork 0 1 1 (bulk k u i)-volumeWork 0 1 1 (bulk l v i)| ≤ 5*e/4 := by
  have hd : Box 0 1 1 (bulk l v i) :=
    (hl.comp continuousOn_fst (fun _ hx => hx.1)).mul
      (((hc i).sub (reverse_box (hc (flipRay i)))).pow 2)
  refine (work_error (e := 5*e/4) zero_le_one zero_le_one
    (bulk_cont h i ⟨zero_le_one,le_rfl⟩) hd ?_).trans (by simp)
  intro t ht x hx
  have hy : 1-x ∈ slab := ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  let a := u i t x-u (flipRay i) t (1-x)
  let c := v i t x-v (flipRay i) t (1-x)
  have hc' : |c| ≤ 2 :=
    ((abs_sub _ _).trans (add_le_add (hv i t ht x hx) (hv (flipRay i) t ht (1-x) hy))).trans
      (by norm_num)
  have hs : |c^2| ≤ 4 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hc' 2).trans (by norm_num)
  have hd' : |a^2-c^2| ≤ 8*e := jump_square_error hu hv he i (flipRay i) ht hx hy
  have he' : 0 ≤ 3*e/16 := (abs_nonneg _).trans (hr t ht)
  change |k t*a^2-l t*c^2| ≤ _
  rw [show k t*a^2-l t*c^2 = k t*(a^2-c^2)+(k t-l t)*c^2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul (hk t ht) hd' (abs_nonneg _) (by norm_num),
    mul_le_mul (hr t ht) hs (abs_nonneg _) he']

theorem heat_errors (h : Transport b k u) (hc : ∀ i, Box 0 1 1 (v i))
    (hl : ContinuousOn l slab) (hb : b ∈ slab) (hk : ∀ t ∈ slab, |k t| ≤ 1/16)
    (hr : ∀ t ∈ slab, |k t-l t| ≤ 3*e/16)
    (hu : Controlled u 1) (hv : Controlled v 1) (he : Near u v e) :
    |dragH u 1 - dragH v 1| ≤ 2*e ∧ |fluidH k u 1-fluidH l v 1| ≤ 5*e/2 ∧
    |solidH k u 1-solidH l v 1| ≤ 5*e/4 ∧ |slipH b u 1-slipH b v 1| ≤ 2*e := by
  have hx : (1:ℝ) ∈ slab := ⟨zero_le_one,le_rfl⟩
  have hf (a : Flow) (ha : ∀ i, Box 0 1 1 (a i)) (i : Idx) :
      ContinuousOn (fun t => a i t 1) slab :=
    (ha i).comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht,hx⟩)
  have hd (a : Flow) (ha : ∀ i, Box 0 1 1 (a i)) :
      IntervalIntegrable (fun t => dragPower (trace a t)) volume 0 1 :=
    ((((hf a ha 0).sub (hf a ha 3)).pow 2).div_const 4).intervalIntegrable_of_Icc zero_le_one
  have hs (a : Flow) (ha : ∀ i, Box 0 1 1 (a i)) :
      IntervalIntegrable (fun t => slipPower b (trace a t)) volume 0 1 := by
    have hi : ContinuousOn (fun t => slipPower b (trace a t)) slab :=
      continuousOn_const.mul (((hf a ha 2).sub (hf a ha 5)).pow 2)
    exact hi.intervalIntegrable_of_Icc zero_le_one
  have hg := layer_error h hc hl hk hr hu hv he
  refine ⟨?_,?_,hg 4,?_⟩
  · refine (integral_error (e := 2*e) zero_le_one (hd u h.cont) (hd v hc) ?_).trans (by simp)
    intro t ht
    simp only [dragPower,trace,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [jump_square_error hu hv he 0 3 ht hx hx]
  · unfold fluidH
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add (hg 0) (hg 2)).trans (by linarith))
  · refine (integral_error (e := 2*e) zero_le_one (hs u h.cont) (hs v hc) ?_).trans (by simp)
    intro t ht
    have hb' : |b*(1-b)| ≤ 1/4 := by
      rw [abs_of_nonneg (mul_nonneg hb.1 (sub_nonneg.mpr hb.2))]
      linarith only [sq_nonneg (b-1/2)]
    simp only [slipPower,trace]
    rw [← mul_sub,abs_mul]
    linarith only [mul_le_mul hb' (jump_square_error hu hv he 2 5 ht hx hx)
      (abs_nonneg _) (by norm_num)]

end Kasumi.Bath
end
#print axioms Kasumi.Bath.jump_square_error
#print axioms Kasumi.Bath.layer_error
#print axioms Kasumi.Bath.heat_errors
