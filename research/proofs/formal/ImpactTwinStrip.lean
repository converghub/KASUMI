import ImpactTwin

/-! Every open strip bounded by distinct self-similar speeds inside
the gas packet has positive four-dimensional volume on every nonempty
observation interval after first contact. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Wedge MeasureTheory Topology

variable {S : Stack} {z : X} {t l r : ℝ}

theorem contact_bound (u : Window S) (h : S.Oriented) (ht : 0 ≤ t) (he : t ≤ u.finish) :
    pos (path 0 0 S.water.v) t ≤ u.right := by
  by_cases ha : t ≤ S.arrive
  · have h₁ := Window.front (S := S)
    have hx := (h₁.1 t ⟨ht,ha⟩).trans (h₁.2 t ⟨ht,ha⟩)
    rw [still_pos] at hx
    exact hx.trans u.right_gt.le
  have hm : t ∈ Set.Icc S.arrive u.finish := ⟨(lt_of_not_ge ha).le,he⟩
  have hx : pos (path 0 0 S.water.v) t ≤ pos (path S.depth S.arrive S.speed) t := by
    by_cases hn : S.water.delta S.load = 0
    · exact u.quiet hn t hm
    have hy := S.water.rear_order S.load
    exact (u.before_return hn t hm).trans (paths_ordered (hy.1.trans hy.2.le) le_rfl t hm)
  have hy := hx.trans ((paths_ordered h.le le_rfl t hm).trans (u.wave t hm))
  rw [still_pos] at hy
  exact hy

theorem strip_volume (u : Window S) (h : S.Oriented) (hn : S.gas.delta S.liquid.load < 0)
    {start finish : ℝ} (hp : 0 ≤ start) (hf : start < finish) (he : finish ≤ u.finish)
    (hl : S.gas.rear S.liquid.load ≤ l) (hw : l < r) (hr : r ≤ S.water.v)
    {P : X → Prop} (hs : ∀ z : X, start < z 0 → z 0 < finish → l*z 0 < z 1 → z 1 < r*z 0 →
      P z) :
    0 < volume (u.box ∩ {z | start < z 0 ∧ z 0 < finish ∧ P z}) := by
  obtain ⟨time,ht,ht'⟩ := exists_between hf
  have ht₀ := hp.trans_lt ht
  obtain ⟨x,hx,hx'⟩ := exists_between (mul_lt_mul_of_pos_right hw ht₀)
  let y : X := ![time,x,1/2,1/2]
  have hm : (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1 := by norm_num
  have hi (i : Slot) {a e : ℝ} (ho : a < y i ∧ y i < e) :
      ∀ᶠ p : X in 𝓝 y, p i ∈ Set.Ioo a e :=
    (continuous_apply i).continuousAt.preimage_mem_nhds (Ioo_mem_nhds ho.1 ho.2)
  have hu : ∀ᶠ p : X in 𝓝 y, l * p 0 < p 1 :=
    (continuousAt_const.mul (continuous_apply 0).continuousAt).eventually_lt
      (continuous_apply 1).continuousAt hx
  have hv : ∀ᶠ p : X in 𝓝 y, p 1 < r * p 0 :=
    (continuous_apply 1).continuousAt.eventually_lt
      (continuousAt_const.mul (continuous_apply 0).continuousAt) hx'
  apply Measure.measure_pos_of_mem_nhds volume (x := y)
  filter_upwards [hi 0 ⟨ht,ht'⟩,hu,hv,hi 2 hm,hi 3 hm] with p h₀ h₁ h₁' h₂ h₃
  have ht₁ := hp.trans h₀.1.le
  have ht₂ := h₀.2.le.trans he
  have hb := u.reflected hn.ne le_rfl le_rfl _ ⟨ht₁,ht₂⟩
  have hc := contact_bound u h ht₁ ht₂
  simp only [path_pos,zero_add,sub_zero] at hb hc
  refine ⟨⟨⟨u.early.le.trans ht₁,ht₂⟩,⟨?_,?_⟩,⟨h₂.1.le,h₂.2.le⟩,h₃.1.le,h₃.2.le⟩,
    h₀.1,h₀.2,hs p h₀.1 h₀.2 h₁ h₁'⟩
  · exact hb.trans ((mul_le_mul_of_nonneg_right hl ht₁).trans h₁.le)
  rw [still_pos]
  exact h₁'.le.trans ((mul_le_mul_of_nonneg_right hr ht₁).trans hc)

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.contact_bound
#print axioms Kasumi.Impact.Echo.strip_volume
