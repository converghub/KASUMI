import horizon_entry
import horizon_contact
import horizon_criterion

noncomputable section
namespace Kasumi.FreeBoundary.Horizon.Boxes
open Coupled hiding elastic
open Set Metric Filter Traction
open scoped Topology

variable {m : Motion} {a T U : ℝ}
variable {water object : Set Vec} {hw : MeasurableSet water} {ho : MeasurableSet object}

/-- The known motion on the occupied side of a flat face and for past
times determines the whole space-time derivative at contact. -/
theorem face_derivative {x u : Vec} {k : ℝ} (ha : 0 < a) (hx : x ∈ cube k)
    (hr : ContDiffAt ℝ 1 (sweepPos m) (a,x))
    (he : ∀ s ∈ Icc 0 a, ∀ y ∈ cube k, m.pos s y = y + s • u) :
    ∀ z : ℝ × Vec, fderiv ℝ (sweepPos m) (a,x) z = (z.1,z.2 + z.1 • u) := by
  let K := Icc 0 a ×ˢ cube k
  have hin : (interior (cube k)).Nonempty := by
    rw [cube,interior_closedBall _ one_ne_zero]
    exact ⟨_,mem_ball_self one_pos⟩
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc ha).prod
    (uniqueDiffOn_convex (convex_closedBall _ _) hin)
  have hx' : (a,x) ∈ K := ⟨right_mem_Icc.mpr ha.le,hx⟩
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (p := (a,x))
  have hg := hf.prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := (a,x))).add (hf.smul_const u))
  have he' : EqOn (sweepPos m) (fun q => (q.1,q.2 + q.1 • u)) K :=
    fun q hq => Prod.ext rfl (he _ hq.1 _ hq.2)
  have hd := (hg.hasFDerivWithinAt.congr he' (he' hx')).fderivWithin (hK _ hx')
  rw [fderivWithin_eq_fderiv (hK _ hx') (hr.differentiableAt le_rfl)] at hd
  intro z
  rw [hd]
  rfl

/-- The face point x lies one unit from the centre 2x. Its inverse
trajectory moves inward, and the admissible ball grows at speed U. -/
theorem inward {x : Vec} (hx : ‖x‖ = 1) (a : ℝ) (hu : 0 < U) :
    ∀ᶠ s in 𝓝[>] a, ball (x - (s-a) • ((-U) • x)) ((s-a)*‖(-U) • x‖) ⊆
      closedBall ((2:ℝ) • x) 1 := by
  have hlt : ∀ᶠ s in 𝓝[>] a, (s-a)*U < 1 := by
    have hc : Continuous (fun s : ℝ => (s-a)*U) := by fun_prop
    have hh : ∀ᶠ r in 𝓝 ((a-a)*U), r < 1 := gt_mem_nhds (by simp)
    exact hc.continuousAt.continuousWithinAt.eventually hh
  filter_upwards [hlt] with s hs
  refine Subset.trans (ball_subset_ball' ?_) ball_subset_closedBall
  have he : x - (s-a) • ((-U) • x) - (2:ℝ) • x = -(1 - (s-a)*U) • x := by
    rw [smul_smul,mul_neg,neg_smul,neg_smul,sub_smul,one_smul,two_smul]
    abel
  rw [dist_eq_norm,he,norm_smul,norm_smul,hx,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_neg,abs_neg,abs_of_pos hu,abs_of_pos (sub_pos.mpr hs)]
  linarith

theorem until_contact (h : Evolution m (body water object hw ho) 0 T (v U))
    (hu : 0 < U) (ht : 1/U ≤ T) :
    ∀ s ∈ Icc 0 (1/U), Match m (body water object hw ho) (v U) s := by
  have sub : Icc 0 (1/U) ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht
  have he : Evolution m (body water object hw ho) 0 (1/U) (v U) :=
    ⟨⟨fun _ hs => h.regular _ (sub hs),fun _ hs => h.mass _ (sub hs),
      fun _ hs => h.momentum _ (sub hs),fun _ hs => h.energy _ (sub hs)⟩,
      h.start,h.speed,h.pos,h.vel⟩
  exact rigidity he (data hw ho U) (nonempty hw ho)
    (fun _ hs => .inl (before hw ho ((lt_div_iff₀ hu).mp hs.2)))

theorem two_velocities (h : Evolution m (body water object hw ho) 0 T (v U))
    (hu : 0 < U) (ht : 1/U ≤ T) :
    m.pos (1/U) (-e) = 0 ∧ m.pos (1/U) e = 0 ∧
    m.vel (1/U) (-e) = U • e ∧ m.vel (1/U) e = (-U) • e := by
  have ha := until_contact h hu ht _ (right_mem_Icc.mpr (one_div_pos.mpr hu).le)
  obtain ⟨hl,hr⟩ := faces hw ho
  exact ⟨(ha.1 hl).trans (impact hu).1,(ha.1 hr).trans (impact hu).2,
    (ha.2 hl).trans (left _ (by norm_num [e])),(ha.2 hr).trans (right _ (by norm_num [e]))⟩

theorem interior_after {x : Vec} {k : ℝ} (hu : 0 < U) (hx : x ∈ cube k) (hn : ‖x‖ = 1)
    (hk : k • e = (2:ℝ) • x) (hp : m.pos (1/U) x = 0)
    (hr : ContDiffAt ℝ 1 (sweepPos m) (1/U,x))
    (he : ∀ s ∈ Icc 0 (1/U), ∀ y ∈ cube k, m.pos s y = y + s • ((-U) • x)) :
    ∀ᶠ s in 𝓝[>] (1/U), (0:Vec) ∈ interior (m.pos s '' cube k) := by
  have hs : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  apply enter hp hr (face_derivative (one_div_pos.mpr hu) hx hr he) _
    (smul_ne_zero (neg_ne_zero.mpr hu.ne') hs)
  rw [cube,hk]
  exact inward hn _ hu

/-- Even allowing two velocities at first contact, any C¹ continuation at
the two preimages places the origin inside both images immediately afterwards. -/
theorem overlap (h : Evolution m (body water object hw ho) 0 T (v U))
    (hu : 0 < U) (ht : 1/U < T)
    (hl : ContDiffAt ℝ 1 (sweepPos m) (1/U,-e)) (hr : ContDiffAt ℝ 1 (sweepPos m) (1/U,e)) :
    ∀ᶠ s in 𝓝[>] (1/U), s ≤ T ∧ (0:Vec) ∈ interior (m.pos s '' cube (-2)) ∩
      interior (m.pos s '' cube 2) := by
  have ha := until_contact h hu ht.le
  obtain ⟨hp,hq,_⟩ := two_velocities h hu ht.le
  have hc (k : ℝ) (y : Vec) (hy : y ∈ cube k) : |y 0 - k| ≤ 1 := by
    rw [cube,mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg zero_le_one] at hy
    simpa [e,Real.norm_eq_abs] using hy 0
  have h₁ : -e ∈ cube (-2) := by
    rw [cube,mem_closedBall,dist_eq_norm,neg_smul,two_smul,
      show -e - -(e + e) = e by abel,norm_e]
  have h₂ : e ∈ cube 2 := by
    rw [cube,mem_closedBall,dist_eq_norm,two_smul,
      show e - (e + e) = -e by abel,norm_neg,norm_e]
  have hleft := interior_after hu h₁ (by rw [norm_neg,norm_e])
    (by rw [neg_smul,smul_neg]) hp hl (by
      intro s hs y hy
      have hy' := (abs_le.mp (hc _ y hy)).2
      rw [(ha s hs).1 (show y ∈ (body water object hw ho).region from Or.inl hy)]
      change y + s • v U y = _
      rw [left U (x := y) (by linarith)]
      simp only [neg_smul,smul_neg,neg_neg])
  have hright := interior_after hu h₂ norm_e rfl hq hr (by
      intro s hs y hy
      have hy' := (abs_le.mp (hc _ y hy)).1
      rw [(ha s hs).1 (show y ∈ (body water object hw ho).region from Or.inr hy)]
      change y + s • v U y = _
      rw [right U (x := y) (by linarith)])
  have hf : ∀ᶠ s in 𝓝[>] (1/U), s < T := (gt_mem_nhds ht : ∀ᶠ s in 𝓝 (1/U), s < T).filter_mono
    nhdsWithin_le_nhds
  filter_upwards [hf,hleft,hright] with s hs h₁ h₂ using ⟨hs.le,h₁,h₂⟩

end Kasumi.FreeBoundary.Horizon.Boxes
end
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.face_derivative
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.inward
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.until_contact
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.two_velocities
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.interior_after
#print axioms Kasumi.FreeBoundary.Horizon.Boxes.overlap
