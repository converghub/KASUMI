import medium_mixed_path

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

def tailProfile (u : ℝ) := ⟪ribbon u,streamAll⟫
def partialProfile (N : ℕ) (u : ℝ) := ⟪ribbon u,streamCut N⟫
def tailError (N : ℕ) := (1/2 : ℝ)^(N*(N+2))

theorem tail_displ (q : Duo) (h : ℝ) (p : Vec) :
    displ streamL (packOcean q h) p 2 = h * tailProfile (p 0) := by
  rw [stream_transverse,packOcean,inner_add_right,real_inner_smul_right,
    ribbon_orthogonal _ _ (stream_embed_tail q),zero_add]
  rfl

theorem profile_unit (u : ℝ) : |tailProfile u| ≤ 1 := by
  simpa [tailProfile,streamCut] using stream_cut_sharp u 0

theorem tail_sample (n : ℕ) : tailProfile (ribbonCenter n) = tailError n := by
  rw [tailProfile,ribbon_probe,real_inner_smul_left,ocean_read,stream_all_tail,ribbonWeight,
    ← pow_add,show n*(n+1)+n = n*(n+2) by ring]
  rfl

/-- Amplitude error and spatial truncation enter separately. -/
theorem tail_interval {h k r : ℝ} (he : |h-k| ≤ r) (N : ℕ) (u : ℝ) :
    |h * tailProfile u - k * partialProfile N u| ≤ r + |k| * tailError N := by
  rw [show h * tailProfile u - k * partialProfile N u =
    (h-k)*tailProfile u + k*(tailProfile u - partialProfile N u) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (profile_unit u)).trans he)
    (mul_le_mul_of_nonneg_left (stream_cut_sharp u N) (abs_nonneg _))

theorem tail_exact (h : ℝ) (N : ℕ) :
    IsGreatest (Set.range fun u : ℝ =>
      |h * tailProfile u - h * partialProfile N u|) (|h| * tailError N) := by
  refine ⟨⟨ribbonCenter N,?_⟩,?_⟩
  · dsimp only
    rw [← mul_sub,abs_mul]
    exact congrArg (|h| * ·) (stream_cut_attained N)
  · rintro _ ⟨u,rfl⟩
    dsimp only
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (stream_cut_sharp u N) (abs_nonneg _)

theorem mixed_surface (q : Duo) (h : ℝ) {u : ℝ} (hu : |u| ≤ 1) :
    ![u,q 0 + profile u * q 1,h*tailProfile u] ∈
      frontier (place streamL (packOcean q h) '' lake.liquid) ∩
      frontier (place streamL (packOcean q h) '' lake.gas) := by
  rw [disjoint_front (A:=lake.liquid) (B:=lake.gas) _ lake.compact
    (triangular_injective _ stream_triangular _).injOn (fun _ h => h.1.1)
    diff_subset lake.partition.2.1.symm]
  refine ⟨Benchmark.point u 0,surface_line hu,?_⟩
  funext i
  rw [place,Pi.add_apply]
  fin_cases i
  · simp [Benchmark.point,displ,streamL]
  · change 0 + displ streamL _ _ 1 = _
    rw [stream_vertical,pack_pick,duo_value,zero_add]
    rfl
  · change 0 + displ streamL _ _ 2 = _
    rw [tail_displ,zero_add]
    rfl

variable {M : ℝ} {x : ℝ → State Ocean}
    (hx : ∀ t : ℝ, 0 ≤ t → OrdinaryMotion (mixedPulse oceanRibbon M) 0 0 t x)
include hx

theorem tail_speed_pos (hM : 1 < M) {t : ℝ} (ht : 0 < t) :
    0 < (compress (x t)).2.1.2 := by
  obtain ⟨hl,hp⟩ := mixed_path hx
  let y := fun s => compress (x s)
  have h0 : y 0 = 0 := (hp 0 le_rfl).1.1
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) := ((hp t ht.le).1.2 s hs).2
  refine early_gain (y:=fun s => (y s).2.1.2) (d:=fun s => (mixedField M (y s)).2.1.2)
    ht (congrArg (fun z : State Trio => z.2.1.2) h0) (fun s hs => second_rate (first_rate (second_rate (hd s hs))))
      (fun _ => Reaction.push_nonneg _) ?_
  have hc : ContinuousAt (fun s => (mixedField M (y s)).2.1.2) 0 :=
    ((hl _).at_continuous.comp (f:=y) (hd _ (left_mem_Icc.mpr ht.le)).continuousAt).snd.fst.snd
  have hh : 0 < (mixedField M (y 0)).2.1.2 := by
    rw [h0]
    change 0 < mixedPush M 0 0
    simpa [mixedPush,readMixed] using (prescribed hM).2.2
  exact (hc.eventually (lt_mem_nhds hh)).filter_mono nhdsWithin_le_nhds

theorem tail_height_pos (hM : 1 < M) {t : ℝ} (ht : 0 < t) :
    0 < (compress (x t)).1.2 := by
  have hp := (mixed_path hx).2
  exact rises (y:=fun s => (compress (x s)).1.2) (d:=fun s => (compress (x s)).2.1.2)
    ht (congrArg (fun z : State Trio => z.1.2) (hp t ht.le).1.1)
    (fun s hs => second_rate (first_rate ((hp t ht.le).1.2 s hs).2))
    (fun _ hs => tail_speed_pos hx hM hs.1)

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.tail_displ
#print axioms Kasumi.FreeBoundary.Medium.profile_unit
#print axioms Kasumi.FreeBoundary.Medium.tail_sample
#print axioms Kasumi.FreeBoundary.Medium.tail_interval
#print axioms Kasumi.FreeBoundary.Medium.tail_exact
#print axioms Kasumi.FreeBoundary.Medium.mixed_surface
#print axioms Kasumi.FreeBoundary.Medium.tail_speed_pos
#print axioms Kasumi.FreeBoundary.Medium.tail_height_pos
