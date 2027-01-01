import free_transport

/-! Positive determinant is incompatible with the first collapse. The
argument uses the equation strictly before collapse and continuity there.
It does not evaluate any pressure formula at zero volume. -/
noncomputable section
namespace Kasumi.FreeBoundary
open Coupled hiding elastic
open Set MeasureTheory

variable {b : Body} {m n : Motion} {c t T : ℝ}

namespace Motion.Solution
theorem collapse (h : m.Solution b c T) (ht : t ∈ Icc 0 T)
    (hz : dilation c t = 0) {x : Vec} (hx : x ∈ b.region) : m.pos t x = 0 := by
  have hlt : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; simp [dilation] at hz)
  have hc : c < 0 := by
    by_contra! ha
    unfold dilation at hz
    linarith [mul_nonneg ha ht.1]
  have hp (u) (hu : u ∈ Ico 0 t) : 0 < dilation c u := by
    unfold dilation at *
    linarith [mul_lt_mul_of_neg_left hu.2 hc]
  have a : EqOn (fun s => m.pos s x) (fun s => dilation c s • x) (Ico 0 t) :=
    fun u hu => (h.particle ⟨hu.1,hu.2.le.trans ht.2⟩ (hp _ hu) hx).1
  have b₁ : ContinuousOn (fun s => m.pos s x) (Icc 0 t) := fun u hu =>
    ((h.regular u ⟨hu.1,hu.2.trans ht.2⟩).kinematic x hx).continuousAt.continuousWithinAt
  have b₂ : ContinuousOn (fun s => dilation c s • x) (Icc 0 t) := fun s _ =>
    ((dilation_rate c s).smul_const x).continuousAt.continuousWithinAt
  have hh := a.of_subset_closure b₁ b₂ Ico_subset_Icc_self (by rw [closure_Ico hlt.ne])
    (right_mem_Icc.mpr ht.1)
  simpa [hz] using hh

theorem positive (h : m.Solution b c T) (hb : b.region.Nonempty)
    (hT : 0 ≤ T) : 0 < dilation c T := by
  by_contra! hn
  have hd : ContinuousOn (dilation c) (Icc 0 T) :=
    fun u _ => (dilation_rate c u).continuousAt.continuousWithinAt
  obtain ⟨s,hs,hz⟩ := intermediate_value_Icc' hT hd
    (show (0:ℝ) ∈ Icc (dilation c T) (dilation c 0) from ⟨hn,by simp [dilation]⟩)
  have hr := h.regular s hs
  have hg := gradient_of_eq (r := dilation c s) hr
    (fun x hx => by rw [h.collapse hs hz hx,hz,zero_smul])
  have bad : (fun _ : Vec => (0:ℝ)) =ᵐ[b.vol] (fun _ => 1) := by
    filter_upwards [hr.orientation,hg] with x hx he
    rw [J,he,← radial_gradient c s x] at hx
    change 0 < (radial c).J s x at hx
    rw [radial_jac,hz] at hx
    norm_num at hx
  obtain ⟨x,hx⟩ := hb
  exact zero_ne_one (Measure.eqOn_of_ae_eq (μ := volume) (s := b.region)
    bad continuousOn_const continuousOn_const b.full hx)
end Motion.Solution

theorem solvable_iff (hb : b.region.Nonempty) (hT : 0 ≤ T) :
    (∃ m : Motion, m.Solution b c T) ↔ 0 < dilation c T :=
  ⟨fun ⟨_,h⟩ => h.positive hb hT,
    fun hp => ⟨radial c,radial_solution b c T fun _ => positive_before hp⟩⟩

namespace Motion.Solution
/-- A solution is specified on physical labels and times. Values of
auxiliary extensions elsewhere are irrelevant for uniqueness. -/
theorem unique (h : m.Solution b c T) (k : n.Solution b c T)
    (ht : t ∈ Icc 0 T) :
    EqOn (m.pos t) (n.pos t) b.region ∧ EqOn (m.vel t) (n.vel t) b.region ∧
    m.F t =ᵐ[b.vol] n.F t ∧ m.J t =ᵐ[b.vol] n.J t := by
  by_cases hb : b.region.Nonempty
  · have hp := positive_before (h.positive hb (ht.1.trans ht.2)) ht
    refine ⟨fun _ hx => (h.particle ht hp hx).1.trans (k.particle ht hp hx).1.symm,
      fun _ hx => (h.particle ht hp hx).2.trans (k.particle ht hp hx).2.symm,?_,?_⟩
    · filter_upwards [h.gradient ht hp,k.gradient ht hp] with x hx hy using hx.1.trans hy.1.symm
    · filter_upwards [h.gradient ht hp,k.gradient ht hp] with x hx hy using hx.2.trans hy.2.symm
  · refine ⟨fun x hx => (hb ⟨x,hx⟩).elim,fun x hx => (hb ⟨x,hx⟩).elim,?_,?_⟩ <;>
      filter_upwards [b.vol_inside] with x hx using (hb ⟨x,hx⟩).elim
end Motion.Solution

end Kasumi.FreeBoundary
end

#print axioms Kasumi.FreeBoundary.Motion.Solution.collapse
#print axioms Kasumi.FreeBoundary.Motion.Solution.positive
#print axioms Kasumi.FreeBoundary.solvable_iff
#print axioms Kasumi.FreeBoundary.Motion.Solution.unique
