import medium_duo_law
import medium_duo_signal

/-! A reading can have zero initial acceleration. The translation row then
controls that reading exactly. Drag from the other readings subsequently
gives it a strict sign even at the threshold. -/
noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material Set Filter
open scoped RealInnerProductSpace Topology

variable (I : Inertia duoKernel lake)

theorem translation_row (y : State Duo) :
    (mass0 lake + I.weight) * acceleration (twin I) y 0 +
      mass1 lake * acceleration (twin I) y 1 = forcing y 0 := by
  have h : bilinear I (acceleration (twin I) y) (vec2 1 0) =
      ⟪applied (twin I) y.2.1 y.2.2 - stress duoKernel lake y.1, vec2 1 0⟫ :=
    solve_work I _ _
  simpa only [duo_mass,vec2_zero,vec2_one,readout_eq,readout,PiLp.sub_apply,
    twin_applied,twin_stress,mul_zero,mul_one,add_zero,sub_zero] using h

theorem translation_positive (y : State Duo) (h : ⟪vec2 3 (17/4),y.2.1⟫ < 0) :
    0 < forcing y 0 := by
  have he : ∑ i, channel i 0 * readout (channel i) y.2.1 = ⟪vec2 3 (17/4),y.2.1⟫ := by
    rw [Fin.sum_univ_four,vec2_work]
    change 1 * (1 * y.2.1 0 + 1 * y.2.1 1) + 1 * (1 * y.2.1 0 + 2 * y.2.1 1) +
      1 * (1 * y.2.1 0 + (5/4) * y.2.1 1) + 0 * (0 * y.2.1 0 + 1 * y.2.1 1) = _
    ring
  simp only [forcing,he,vec2_zero,mul_one]
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg
    (add_pos_of_pos_of_nonneg one_pos (le_max_right _ _)) h).trans_le (Reaction.push_nonneg _))

theorem initial_readout_zero (s : ℝ) :
    ⟪vec2 1 s,acceleration (twin I) (start (vec2 0 1) 0)⟫ = 0 ↔
    mass1 lake = s * (mass0 lake + I.weight) := by
  have hk := add_pos lake_stiffness.1 lake_stiffness.2
  rw [twin_start,vec2_work,invert2,vec2_zero,vec2_one,one_mul,← mul_div_assoc,
    ← add_div,div_eq_zero_iff]
  simp only [(det_pos lake I).ne',or_false]
  rw [show (mass2 lake + I.weight) * 0 - mass1 lake * (-(momentA lake + momentB lake)) +
      s * ((mass0 lake + I.weight) * (-(momentA lake + momentB lake)) - mass1 lake * 0) =
      (mass1 lake - s * (mass0 lake + I.weight)) * (momentA lake + momentB lake) by ring,
    mul_eq_zero]
  simp only [hk.ne',or_false,sub_eq_zero]

variable {x : ℝ → State Duo} (hx : ∀ t, 0 ≤ t → Weak (twin I) (vec2 0 1) 0 t x)

include hx in
theorem zero_accel_response {s : ℝ} (hs : s < 17/12)
    (he : ⟪vec2 1 s,acceleration (twin I) (start (vec2 0 1) 0)⟫ = 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), s < ⟪vec2 1 s,(x t).1⟫ ∧ 0 < ⟪vec2 1 s,(x t).2.1⟫ := by
  let q := fun t => (x t).1
  let v := fun t => (x t).2.1
  let a := fun t => acceleration (twin I) (x t)
  have h0 := (hx 0 le_rfl).1
  have hv : v 0 = 0 := by rw [show v 0 = (x 0).2.1 from rfl,h0]; rfl
  have hq (t : ℝ) (ht : 0 ≤ t) : HasDerivAt q (v t) t :=
    ((hx t ht).2 t (right_mem_Icc.mpr ht)).2.1
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt v (a t) t :=
    first_rate (second_rate (((weak_iff.mp (hx t ht)).2 t (right_mem_Icc.mpr ht)).2))
  have hm := (initial_readout_zero I s).mp he
  have hp : 0 < mass0 lake + I.weight := by
    linarith only [interior_ratio.1,interior_ratio.2,I.nonneg]
  have hn : a 0 1 < 0 := by
    rw [show a 0 = acceleration (twin I) (x 0) from rfl,h0,twin_start,invert2,vec2_one,
      mul_zero,sub_zero]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp
      (neg_neg_of_pos (add_pos lake_stiffness.1 lake_stiffness.2))) (det_pos lake I)
  have ht : ⟪vec2 3 (17/4),a 0⟫ < 0 := by
    have hc : ⟪vec2 1 s,a 0⟫ = 0 := by unfold a; rw [h0]; exact he
    rw [vec2_work] at hc ⊢
    linarith only [hc,mul_neg_of_pos_of_neg (sub_pos.mpr hs) hn]
  obtain ⟨r,hr,hw⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (response hq hv (hd 0 le_rfl) _ ht)
  have hvd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun u => ⟪vec2 1 s,v u⟫) ⟪vec2 1 s,a t⟫ t :=
    (innerSL ℝ (vec2 1 s)).hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have hf : StrictMonoOn (fun u => ⟪vec2 1 s,v u⟫) (Ico 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico 0 r)
    · exact fun u hu => (hvd u hu.1).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      rw [(hvd u hu.1.le).deriv,vec2_work]
      have ht := translation_positive (x u) (hw hu).2
      rw [← translation_row I,hm] at ht
      exact pos_of_mul_pos_right (by unfold a; linarith only [ht]) hp.le
  have hvp (u : ℝ) (hu : u ∈ Ioo 0 r) : 0 < ⟪vec2 1 s,v u⟫ := by
    simpa only [hv,inner_zero_right] using hf ⟨le_rfl,hr⟩ ⟨hu.1.le,hu.2⟩ hu.1
  have hqd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun u => ⟪vec2 1 s,q u⟫) ⟪vec2 1 s,v t⟫ t :=
    (innerSL ℝ (vec2 1 s)).hasFDerivAt.comp_hasDerivAt t (hq t ht)
  have hg : StrictMonoOn (fun u => ⟪vec2 1 s,q u⟫) (Ico 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico 0 r)
    · exact fun u hu => (hqd u hu.1).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ico] at hu
      rw [(hqd u hu.1.le).deriv]
      exact hvp u hu
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨r,hr,fun t ht => ⟨?_,hvp t ht⟩⟩
  have hj : ⟪vec2 1 s,q 0⟫ = s := by
    simp only [q,h0,start,vec2_work,vec2_zero,vec2_one,mul_zero,mul_one,zero_add]
  exact lt_of_eq_of_lt hj.symm (hg ⟨le_rfl,hr⟩ ⟨ht.1.le,ht.2⟩ ht.1)

include hx in
theorem center_tie (he : I.weight = mass1 lake - mass0 lake) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 1 < (x t).1 0 + (x t).1 1 ∧
      0 < (x t).2.1 0 + (x t).2.1 1 := by
  have h := zero_accel_response I hx (s:=1) (by norm_num)
    ((initial_readout_zero I 1).mpr (by linarith only [he]))
  simpa only [vec2_work,one_mul] using h

include hx in
theorem inclusion_motion :
    ∀ᶠ t in 𝓝[>] (0:ℝ), readout (vec2 1 (5/4)) (x t).2.1 ≠ 0 := by
  have h0 := (hx 0 le_rfl).1
  have hv : (x 0).2.1 = 0 := by rw [h0]; rfl
  have hq (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt (fun s => (x s).1) (x t).2.1 t :=
    ((hx t ht).2 t (right_mem_Icc.mpr ht)).2.1
  have hd : HasDerivAt (fun s => (x s).2.1)
      (acceleration (twin I) (start (vec2 0 1) 0)) 0 := by
    rw [← h0]
    exact first_rate (second_rate (((weak_iff.mp (hx 0 le_rfl)).2 0 ⟨le_rfl,le_rfl⟩).2))
  simp_rw [← readout_eq]
  rcases lt_trichotomy ⟪vec2 1 (5/4),acceleration (twin I) (start (vec2 0 1) 0)⟫ 0 with h|h|h
  · exact (response hq hv hd _ h).mono fun _ ht => ht.2.ne
  · exact (zero_accel_response I hx (by norm_num) h).mono fun _ ht => ht.2.ne'
  · exact (response_pos hq hv hd _ h).mono fun _ ht => ht.2.ne'

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.translation_row
#print axioms Kasumi.FreeBoundary.Medium.translation_positive
#print axioms Kasumi.FreeBoundary.Medium.initial_readout_zero
#print axioms Kasumi.FreeBoundary.Medium.zero_accel_response
#print axioms Kasumi.FreeBoundary.Medium.center_tie
#print axioms Kasumi.FreeBoundary.Medium.inclusion_motion
