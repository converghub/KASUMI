import bath_flux

/-! Opposite rays use reflected spatial coordinates. Reversing one
coordinate makes the two momenta cancel pointwise and leaves precisely
the square of the traction in the energy equation. -/
noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory Kasumi.Antiplane

variable {b t : ℝ} {k : ℝ → ℝ} {u : Flow}

def reversed (F : Field) : Field := fun r x => F r (1-x)
def exchange (k : ℝ → ℝ) (u : Flow) (i : Idx) : Field :=
  fun r x => u i r x * source k u i r x

theorem reverse_work (F : Field) (t : ℝ) :
    volumeWork 0 1 t (reversed F) = volumeWork 0 1 t F := by
  apply intervalIntegral.integral_congr
  intro r _
  dsimp [reversed]
  rw [intervalIntegral.integral_comp_sub_left (F r) 1,sub_self,sub_zero]

theorem reverse_box {F : Field} (h : Box 0 1 t F) : Box 0 1 t (reversed F) :=
  h.comp (continuousOn_fst.prodMk (continuousOn_const.sub continuousOn_snd))
    (fun _ hq => ⟨hq.1,sub_nonneg.mpr hq.2.2,sub_le_self _ hq.2.1⟩)

theorem source_box (h : Transport b k u) (i : Idx) : Box 0 1 1 (source k u i) :=
  (h.rate.comp continuousOn_fst (fun _ hx => hx.1)).mul
    ((reverse_box (h.cont (flipRay i))).sub (h.cont i))

theorem exchange_box (h : Transport b k u) (i : Idx) (ht : t ∈ slab) :
    Box 0 1 t (exchange k u i) :=
  (ContinuousOn.mul (h.cont i) (source_box h i)).mono
    (fun _ hx => ⟨⟨hx.1.1,hx.1.2.trans ht.2⟩,hx.2⟩)

theorem negative_work (F : Field) (t : ℝ) :
    volumeWork 0 1 t (fun r x => -F r x) = -volumeWork 0 1 t F := by
  simp only [volumeWork,intervalIntegral.integral_neg]

theorem mass_pair (k : ℝ → ℝ) (u : Flow) (i : Idx) (t : ℝ) :
    volumeWork 0 1 t (source k u i) + volumeWork 0 1 t (source k u (flipRay i)) = 0 := by
  have he : reversed (source k u (flipRay i)) = fun r x => -source k u i r x := by
    funext r x
    rw [reversed,source,flip_twice,sub_sub_cancel,source]
    ring
  rw [← reverse_work (source k u (flipRay i)),he,negative_work,add_neg_cancel]

theorem energy_pair (h : Transport b k u) (i : Idx) (ht : t ∈ slab) :
    volumeWork 0 1 t (exchange k u i) + volumeWork 0 1 t (exchange k u (flipRay i)) =
      -volumeWork 0 1 t (bulk k u i) := by
  have he : exchange k u i + reversed (exchange k u (flipRay i)) =
      fun r x => -bulk k u i r x := by
    funext r x
    simp only [Pi.add_apply,exchange,reversed,source,flip_twice,sub_sub_cancel,bulk]
    ring
  rw [← reverse_work (exchange k u (flipRay i)),
    ← plus_work zero_le_one ht.1 (exchange_box h i ht)
      (reverse_box (exchange_box h (flipRay i) ht)),he,negative_work]

theorem mass_source (k : ℝ → ℝ) (u : Flow) (t : ℝ) :
    (∑ i, volumeWork 0 1 t (source k u i)) = 0 := by
  rw [six_terms]
  change (volumeWork 0 1 t (source k u 0) + volumeWork 0 1 t (source k u (flipRay 0))) +
    (volumeWork 0 1 t (source k u 2) + volumeWork 0 1 t (source k u (flipRay 2))) +
    (volumeWork 0 1 t (source k u 4) + volumeWork 0 1 t (source k u (flipRay 4))) = 0
  rw [mass_pair,mass_pair,mass_pair,add_zero,add_zero]

theorem energy_source (h : Transport b k u) (ht : t ∈ slab) :
    (∑ i, volumeWork 0 1 t (exchange k u i)) = -(fluidH k u t + solidH k u t) := by
  rw [six_terms]
  change (volumeWork 0 1 t (exchange k u 0) + volumeWork 0 1 t (exchange k u (flipRay 0))) +
    (volumeWork 0 1 t (exchange k u 2) + volumeWork 0 1 t (exchange k u (flipRay 2))) +
    (volumeWork 0 1 t (exchange k u 4) + volumeWork 0 1 t (exchange k u (flipRay 4))) = _
  rw [energy_pair h _ ht,energy_pair h _ ht,energy_pair h _ ht,fluidH,solidH]
  ring

theorem bulk_cont (h : Transport b k u) (i : Idx) (ht : t ∈ slab) :
    Box 0 1 t (bulk k u i) := by
  have hc : Box 0 1 1 (bulk k u i) :=
    (h.rate.comp continuousOn_fst (fun _ hx => hx.1)).mul
      (((h.cont i).sub (reverse_box (h.cont (flipRay i)))).pow 2)
  exact hc.mono (fun _ hx => ⟨⟨hx.1.1,hx.1.2.trans ht.2⟩,hx.2⟩)

theorem bulk_grows (h : Transport b k u) (hk : ∀ r ∈ slab, 0 ≤ k r)
    (i : Idx) {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ∈ slab) :
    volumeWork 0 1 s (bulk k u i) ≤ volumeWork 0 1 t (bulk k u i) := by
  refine intervalIntegral.integral_mono_interval le_rfl hs hst ?_
    (box_time zero_le_one ht.1 (bulk_cont h i ht))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
    mul_nonneg (hk r ⟨hr.1.le,hr.2.trans ht.2⟩) (sq_nonneg _)

theorem heat_grows (h : Transport b k u) (hb : b ∈ slab) (hk : ∀ r ∈ slab, 0 ≤ k r)
    {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ∈ slab) :
    dragH u s ≤ dragH u t ∧ fluidH k u s ≤ fluidH k u t ∧
    solidH k u s ≤ solidH k u t ∧ slipH b u s ≤ slipH b u t := by
  have hc (i : Idx) := face_cont h i (x := 1) (by norm_num [slab]) ht
  have hd : ContinuousOn (fun r => dragPower (trace u r)) (Icc 0 t) :=
    ((((hc 0).sub (hc 3)).pow 2).div_const 4)
  have hl : ContinuousOn (fun r => slipPower b (trace u r)) (Icc 0 t) :=
    continuousOn_const.mul (((hc 2).sub (hc 5)).pow 2)
  refine ⟨?_,add_le_add (bulk_grows h hk 0 hs hst ht) (bulk_grows h hk 2 hs hst ht),
    bulk_grows h hk 4 hs hst ht,?_⟩
  · refine intervalIntegral.integral_mono_interval le_rfl hs hst ?_
      (hd.intervalIntegrable_of_Icc ht.1)
    exact Filter.Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (by norm_num)
  · refine intervalIntegral.integral_mono_interval le_rfl hs hst ?_
      (hl.intervalIntegrable_of_Icc ht.1)
    exact Filter.Eventually.of_forall fun _ =>
      mul_nonneg (mul_nonneg hb.1 (sub_nonneg.mpr hb.2)) (sq_nonneg _)

theorem heat_nonneg (h : Transport b k u) (hb : b ∈ slab) (hk : ∀ r ∈ slab, 0 ≤ k r)
    (ht : t ∈ slab) :
    0 ≤ dragH u t ∧ 0 ≤ fluidH k u t ∧ 0 ≤ solidH k u t ∧ 0 ≤ slipH b u t := by
  simpa only [dragH,fluidH,solidH,slipH,volumeWork,intervalIntegral.integral_same,add_zero]
    using heat_grows h hb hk le_rfl ht.1 ht

end Kasumi.Bath
end
#print axioms Kasumi.Bath.reverse_work
#print axioms Kasumi.Bath.reverse_box
#print axioms Kasumi.Bath.source_box
#print axioms Kasumi.Bath.exchange_box
#print axioms Kasumi.Bath.negative_work
#print axioms Kasumi.Bath.mass_pair
#print axioms Kasumi.Bath.energy_pair
#print axioms Kasumi.Bath.mass_source
#print axioms Kasumi.Bath.energy_source
#print axioms Kasumi.Bath.bulk_cont
#print axioms Kasumi.Bath.bulk_grows
#print axioms Kasumi.Bath.heat_grows
#print axioms Kasumi.Bath.heat_nonneg
