import ImpactCoarseSigns

/-! To approach the diameter bound, pair thin strips on opposite
sides of the wave. Such cells need not be connected. The pure parts
of the layer are themselves tiled with cells of permitted width. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge MeasureTheory Finset

def strip (l δ : ℝ) (j : ℕ) := slab (l + j*δ) (l + (j+1)*δ)

def paired (x δ : ℝ) (n : ℕ) (j : Fin n) :=
  strip (x - n*δ) δ j + strip x δ j

variable {l r δ x H : ℝ} {n : ℕ}

theorem zero_strip (l : ℝ) : slab l l = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  simp [slab,footprint,Real.volume_Icc_pi,Fin.prod_univ_three]

theorem strips_span (l : ℝ) (h : 0 ≤ δ) (n : ℕ) :
    (∑ j : Fin n, strip l δ j) = slab l (l + n*δ) := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [zero_strip]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ,
      slab_join (le_add_of_nonneg_right (show 0 ≤ (n:ℝ)*δ by positivity))
        (show l + n*δ ≤ l + (n+1)*δ by linarith only [h])]
    rfl

theorem edge_tiling (h : 0 < H) (he : l ≤ r) :
    ∃ (n : ℕ) (m : Fin n → Measure Vec), slab l r = ∑ j, m j ∧ ∀ j, Width 0 H (m j) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((r-l)/H)
  have hp : 0 < (n:ℝ) := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr he) h.le) hn
  let δ := (r-l) / (n:ℝ)
  have hd : 0 ≤ δ := div_nonneg (sub_nonneg.mpr he) hp.le
  have hw : δ ≤ H := (div_le_iff₀ hp).mpr
    (((div_lt_iff₀ h).mp hn).le.trans_eq (mul_comm _ _))
  refine ⟨n,fun j => strip l δ j,?_,?_⟩
  · rw [strips_span l hd,show l + n*δ = r by unfold δ; rw [mul_div_cancel₀ _ hp.ne']; ring]
  intro j
  refine ⟨_,_,?_,(slab_ae (l+j.val*δ) (l+(j.val+1)*δ)).mono fun _ e => ⟨e.1.le,e.2.1⟩⟩
  linarith only [hw]

theorem paired_span (x : ℝ) (h : 0 ≤ δ) (n : ℕ) :
    (∑ j : Fin n, paired x δ n j) = slab (x-n*δ) (x+n*δ) := by
  have hδ : 0 ≤ (n:ℝ)*δ := by positivity
  unfold paired
  rw [sum_add_distrib,strips_span _ h,strips_span _ h,sub_add_cancel,
    ←slab_join (sub_le_self _ hδ) (le_add_of_nonneg_right hδ)]

theorem paired_width (x : ℝ) (j : Fin n) (hd : 0 ≤ δ) (he : (n+1:ℝ)*δ = H) :
    Width 0 H (paired x δ n j) := by
  have hδ : 0 ≤ (n:ℝ)*δ := by positivity
  refine ⟨x-n*δ + j.val*δ,x+(j.val+1)*δ,by linarith only [he],ae_add_measure_iff.mpr ⟨?_,?_⟩⟩
  · filter_upwards [slab_ae (x-n*δ + j.val*δ) (x-n*δ + (j.val+1)*δ)] with p hp
    exact ⟨hp.1.le,hp.2.1.trans (by linarith only [hδ])⟩
  filter_upwards [slab_ae (x + j.val*δ) (x + (j.val+1)*δ)] with p hp
  exact ⟨le_trans (by linarith only [hδ]) hp.1.le,hp.2.1⟩

theorem split_real {μ ν : Measure Vec} {s : Set Vec}
    (hl : ∀ᵐ p ∂μ, p ∈ s) (hr : ∀ᵐ p ∂ν, p ∈ sᶜ) :
    (μ+ν).real s = μ.real Set.univ := by
  have hz : ν.restrict s = 0 := Measure.restrict_eq_zero.mpr
    (by simpa only [Set.mem_compl_iff,not_not] using ae_iff.mp hr)
  have hp : (μ+ν).restrict s = μ := by
    rw [Measure.restrict_add,Measure.restrict_eq_self_of_ae_mem hl,hz,add_zero]
  have he := congrArg (fun m : Measure Vec => m.real Set.univ) hp
  simpa only [measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter] using he

theorem strip_real (l : ℝ) (j : ℕ) (hd : 0 ≤ δ) :
    (strip l δ j).real Set.univ = δ := by
  rw [strip,slab_volume (by linarith only [hd])]
  ring

theorem paired_volumes (x : ℝ) (j : Fin n) (hd : 0 ≤ δ) :
    (paired x δ n j).real (Plane x) = δ ∧ (paired x δ n j).real (Plane x)ᶜ = δ := by
  have hj : (j.val:ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hl : ∀ᵐ p ∂strip (x-n*δ) δ j, p ∈ Plane x := by
    filter_upwards [slab_ae (x-n*δ + j.val*δ) (x-n*δ + (j.val+1)*δ)] with p hp
    exact hp.2.1.trans (by linarith only [mul_le_mul_of_nonneg_right hj hd])
  have hr : ∀ᵐ p ∂strip x δ j, p ∈ (Plane x)ᶜ := by
    filter_upwards [slab_ae (x + j.val*δ) (x + (j.val+1)*δ)] with p hp
    exact not_le.mpr ((le_add_of_nonneg_right (by positivity)).trans_lt hp.1)
  refine ⟨(split_real hl hr).trans (strip_real _ _ hd),?_⟩
  rw [paired,add_comm,split_real hr (by rwa [compl_compl]),strip_real _ _ hd]

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.zero_strip
#print axioms Kasumi.Impact.Coarse.strips_span
#print axioms Kasumi.Impact.Coarse.edge_tiling
#print axioms Kasumi.Impact.Coarse.paired_span
#print axioms Kasumi.Impact.Coarse.paired_width
#print axioms Kasumi.Impact.Coarse.split_real
#print axioms Kasumi.Impact.Coarse.strip_real
#print axioms Kasumi.Impact.Coarse.paired_volumes
