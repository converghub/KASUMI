import sweep_operator

noncomputable section
namespace Kasumi.FreeBoundary.Material.Sweep
open Coupled hiding elastic
open Set Filter
open scoped Topology

open Kasumi.Reaction
variable {ι : Type*} [Fintype ι] {E : ι → Element} {x y : ℝ}

def drive (d : Driver) := 2*d.m*d.h*d.v + d.h^2*d.A*push d.U
def ceiling (d : Driver) (E : ι → Element) :=
  stored E 0 + (drive d)^2/(8*d.m*d.h^2)

theorem inward (d : Driver) (E : ι → Element) {x : ℝ} (h : ceiling d E ≤ stored E x) :
    0 ≤ residual d E x * x := by
  have hm := d.hm
  have hh := d.hh
  have hu : 0 ≤ (push d.U - push (d.U-x/d.h))*x := by
    rcases le_total 0 x with hn|hn
    · exact mul_nonneg (sub_nonneg.mpr (push_mono
        (sub_le_self _ (div_nonneg hn hh.le)))) hn
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr
        (push_mono ((le_sub_self_iff _).mpr (div_nonpos_of_nonpos_of_nonneg hn hh.le)))) hn
  have hk : 0 ≤ 2*d.m*x^2 - drive d*x + d.h^2*(stored E x-stored E 0) := by
    rw [ceiling,add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)] at h
    apply nonneg_of_mul_nonneg_right _ (show 0 < 8*d.m by positivity)
    nlinarith only [h,sq_nonneg (4*d.m*x-drive d)]
  have ht := mul_nonneg (mul_nonneg (sq_nonneg d.h) d.ha) hu
  unfold drive at hk
  unfold residual
  rw [← secant_work E x] at hk
  linarith only [hk,ht]

theorem signs (d : Driver) (E : ι → Element) :
    ∃ l u : ℝ, l < u ∧ (∀ s ∈ Icc l u, Safe E s) ∧
      residual d E l ≤ 0 ∧ 0 ≤ residual d E u := by
  let R := (|residual d E 0|+1)/(2*d.m)
  have hm := d.hm
  have hr : 0 < R := by unfold R; positivity
  have he : 2*d.m*R = |residual d E 0|+1 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨l,u,hl,hu,hs,ha,hb⟩ := section_bounds E hr (ceiling d E)
  have ht := hl.trans hu
  refine ⟨l,u,ht,hs,?_,?_⟩
  · rcases ha with ha | ha
    · have hf := strong d (hs l (left_mem_Icc.mpr ht.le)) (safe_zero E) hl.le
      rw [ha] at hf ⊢
      linarith only [hf,he,le_abs_self (residual d E 0)]
    · exact le_of_not_gt fun h => not_le.mpr (mul_neg_of_pos_of_neg h hl) (inward d E ha)
  · rcases hb with hb | hb
    · have hf := strong d (safe_zero E) (hs u (right_mem_Icc.mpr ht.le)) hu.le
      rw [hb] at hf ⊢
      linarith only [hf,he,neg_le_abs (residual d E 0)]
    · exact le_of_not_gt fun h => not_le.mpr (mul_neg_of_neg_of_pos h hu) (inward d E hb)

def Solves (d : Driver) (E : ι → Element) (x : ℝ) := Safe E x ∧ residual d E x = 0

theorem reference_free (d : Driver) (hx : Solves d E x) (hy : Safe E y) :
    |y-x| ≤ |residual d E y| / (2*d.m) := by
  have h := residual_estimate d hx.1 hy
  rw [hx.2,sub_zero] at h
  rw [le_div_iff₀ (mul_pos (by norm_num) d.hm),mul_comm]
  exact h

theorem solve (d : Driver) (E : ι → Element) : ∃! x : ℝ, Solves d E x := by
  obtain ⟨l,u,ht,hs,hl,hu⟩ := signs d E
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc ht.le
    (show ContinuousOn (residual d E) (Icc l u) from
      fun z hz => (regular d (hs z hz)).continuousWithinAt) (show (0:ℝ) ∈ _ from ⟨hl,hu⟩)
  have hr : Solves d E x := ⟨hs x hx,he⟩
  refine ⟨x,hr,?_⟩
  intro y hy
  have ha := reference_free d hr hy.1
  rw [hy.2,abs_zero,zero_div,abs_nonpos_iff] at ha
  exact sub_eq_zero.mp ha

end Kasumi.FreeBoundary.Material.Sweep
end
#print axioms Kasumi.FreeBoundary.Material.Sweep.inward
#print axioms Kasumi.FreeBoundary.Material.Sweep.signs
#print axioms Kasumi.FreeBoundary.Material.Sweep.reference_free
#print axioms Kasumi.FreeBoundary.Material.Sweep.solve
