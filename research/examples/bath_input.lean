import bath_response

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane

variable {b β r : ℝ} {A B : ℝ → ℝ} {g : Profile} {u v : Flow}

theorem drive_bound {c : ℝ} (hβ : β ∈ slab) (g : Profile) (hv : Controlled v c)
    (hr : ∀ t ∈ slab, |A t - B t| ≤ r) :
    Near (drive β A g v) (drive β B g v) (r/32*(c+c)) := by
  intro i t ht x hx
  have hc : |clip (heatIn A g v t) - clip (heatIn B g v t)| ≤ r := by
    refine (clip_error 0 _ _).trans ?_
    rw [heatIn,heatIn,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub]
    exact hr t ht
  have hk : |rateK β A g v t - rateK β B g v t| ≤ r/32 := by
    unfold rateK
    rw [← sub_div,add_sub_add_left_eq_sub,← mul_sub,abs_div,abs_mul,abs_of_nonneg hβ.1,
      abs_of_pos (by norm_num : (0:ℝ)<32)]
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) hβ.2).trans hc)
      (by norm_num)
  have hy : 1-x ∈ slab := ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  have hj := (abs_sub _ _).trans (add_le_add (hv (flipRay i) t ht _ hy) (hv i t ht x hx))
  unfold drive source
  rw [← sub_mul,abs_mul]
  exact mul_le_mul hk hj (abs_nonneg _) ((abs_nonneg _).trans hk)

theorem drive_input (hβ : β ∈ slab) (g : Profile) (hv : Controlled v 1)
    (hr : ∀ t ∈ slab, |A t - B t| ≤ r) :
    Near (drive β A g v) (drive β B g v) (r/16) := by
  rw [show r / 16 = r/32*(1+1) by ring]
  exact drive_bound hβ g hv hr

theorem response_input (hb : b ∈ slab) (hβ : β ∈ slab) (hg : Initial b g)
    (h : Response b β A g u) (k : Response b β B g v)
    (hr : ∀ t ∈ slab, |A t - B t| ≤ r) :
    Near u v (r / 8) ∧ ∀ t ∈ slab, |heatIn A g u t - heatIn B g v t| ≤ 7 * r / 4 := by
  let m := dist (readOn u h.solves.cont) (readOn v k.solves.cont)
  have hm : 0 ≤ m := dist_nonneg
  have hr₀ : 0 ≤ r := (abs_nonneg _).trans (hr 0 ⟨le_rfl,zero_le_one⟩)
  have he := (metric_estimate h.solves.cont k.solves.cont hm).mp le_rfl
  have hu := solution_bound hb hβ hg h
  have hv := solution_bound hb hβ hg k
  have hd := drive_error hβ A g h.solves.cont k.solves.cont hu hv he
  have hf : Controlled (drive β A g u - drive β B g v) (m/2+r/16) := by
    intro i t ht x hx
    exact (abs_sub_le _ (drive β A g v i t x) _).trans
      (add_le_add (hd i t ht x hx) (drive_input hβ g hv hr i t ht x hx))
  have hs := uniform_estimate hb (ray_diff (run_system h) (run_system k)) hf
    (d := 0) (fun i x hx => by simp [h.initial i x hx,k.initial i x hx])
  have hh : m ≤ 0 + (m/2+r/16) :=
    (metric_estimate h.solves.cont k.solves.cont (by positivity)).mpr hs
  constructor
  · intro i t ht x hx
    exact (he i t ht x hx).trans (by linarith only [hh])
  · intro t ht
    rw [heatIn,heatIn,sub_sub_sub_comm,add_sub_add_right_eq_sub]
    refine (abs_sub _ _).trans ?_
    linarith only [hh,hr t ht,energy_error h.solves.cont k.solves.cont hu hv he ht]

end Kasumi.Bath
end
#print axioms Kasumi.Bath.drive_bound
#print axioms Kasumi.Bath.drive_input
#print axioms Kasumi.Bath.response_input
