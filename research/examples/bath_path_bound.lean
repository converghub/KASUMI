import bath_paths

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


variable {b e : ℝ} {g : Profile} {F H : Flow}

theorem line_error (hF : ∀ i, Cts (F i)) (hH : ∀ i, Cts (H i))
    (hc : Near F H e) (i : Idx) {y l r : ℝ}
    (hl : 0 ≤ l) (hm : l ≤ r) (hr : r ≤ 1) (ha : 0 ≤ y+l) (hb : y+r ≤ 1) :
    |lineInt (F i) y l r-lineInt (H i) y l r| ≤ (r-l)*e := by
  have hi {v : Field} (hv : Cts v) : Continuous (fun z => v z (y+z)) :=
    Continuous.comp hv (continuous_id.prodMk (continuous_const.add continuous_id))
  exact integral_error hm ((hi (hF i)).intervalIntegrable _ _) ((hi (hH i)).intervalIntegrable _ _)
    (fun z hz => hc i z ⟨hl.trans hz.1,hz.2.trans hr⟩ (y+z)
      ⟨by linarith only [ha,hz.1],by linarith only [hb,hz.2]⟩)

theorem direct_error (g : Profile) (hF : ∀ i, Cts (F i)) (hH : ∀ i, Cts (H i))
    (hc : Near F H e) (i : Idx) {t x : ℝ} (ht : 0 ≤ t) (hx : t ≤ x) (hx' : x ≤ 1) :
    |direct g F i t x-direct g H i t x| ≤ t*e := by
  simpa only [direct,add_sub_add_left_eq_sub,sub_zero] using
    line_error hF hH hc i (y := x-t) le_rfl ht (hx.trans hx') (by linarith) (by linarith)

theorem run_error (hb : b ∈ slab) (g : Profile) (hF : ∀ i, Cts (F i))
    (hH : ∀ i, Cts (H i)) (hc : Near F H e) : Near (run b g F) (run b g H) e := by
  intro i t ht x hx
  have h0 : 0 ≤ e := (abs_nonneg _).trans (hc i t ht x hx)
  apply le_trans _ (mul_le_of_le_one_left h0 ht.2)
  simp only [run]
  split
  · next h => exact direct_error g hF hH hc i ht.1 h hx.2
  · next h =>
    have h₁ := sub_nonneg.mpr (le_of_not_ge h)
    have h₂ : t-x ≤ 1 := by linarith only [ht.2,hx.1]
    have hs := scatter_near hb (v := out g F (t-x)) (w := out g H (t-x))
      (d := (t-x)*e) (fun j => direct_error g hF hH hc j h₁ h₂ le_rfl) i
    have hd := line_error hF hH hc i (y := x-t) h₁ (sub_le_self t hx.1) ht.2
      (by linarith) (by linarith only [hx.2])
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add hs hd).trans (by linarith))

theorem run_size (hb : b ∈ slab) (hg : Initial b g) (hF : ∀ i, Cts (F i))
    (hf : Controlled F (1/8)) : Controlled (run b g F) 1 := by
  let H : Flow := fun _ _ _ => 0
  have hz : ∀ i, Cts (H i) := fun _ => continuous_const
  have he : Near F H (1/8) := by simpa [Near,Controlled,H] using hf
  intro i t ht x hx
  have hr : |run b g H i t x| ≤ 7/8 := by
    simp only [run]
    split
    · next h =>
      simpa [direct,lineInt,H] using hg.size i (x-t) ⟨sub_nonneg.mpr h,
        sub_le_self x ht.1 |>.trans hx.2⟩
    · next h =>
      have hc : ∀ j, |out g H (t-x) j| ≤ 7/8 := by
        intro j
        simpa [out,direct,lineInt,H] using hg.size j (1-(t-x))
          ⟨by linarith only [ht.2,hx.1],by linarith only [h]⟩
      simpa [lineInt,H] using scatter_size hb hc i
  have hu := run_error hb g hF hz he i t ht x hx
  linarith only [hr,hu,abs_sub_abs_le_abs_sub (run b g F i t x) (run b g H i t x)]

end Kasumi.Bath
end
#print axioms Kasumi.Bath.line_error
#print axioms Kasumi.Bath.direct_error
#print axioms Kasumi.Bath.run_error
#print axioms Kasumi.Bath.run_size
