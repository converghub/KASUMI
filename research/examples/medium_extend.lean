import medium_tube
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! Continuation in a Banach space. A bounded speed gives a left limit.
Continuation additionally needs the limit to belong to the open state domain. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Set Metric Filter
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {U : Set E} {x₀ : E} {b T : ℝ}

theorem deriv_limit [CompleteSpace E] (hb : 0 < b) {y d : ℝ → E} {C : ℝ}
    (hd : ∀ t ∈ Ico 0 b, HasDerivAt y (d t) t ∧ ‖d t‖ ≤ C) :
    ∃ z, Tendsto y (𝓝[<] b) (𝓝 z) := by
  have hc := (norm_nonneg _).trans (hd 0 ⟨le_rfl,hb⟩).2
  have hl : LipschitzOnWith ⟨C,hc⟩ y (Ico 0 b) :=
    (convex_Ico 0 b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := d) (fun s h => (hd s h).1.hasDerivWithinAt)
      (fun s h => NNReal.coe_le_coe.mp (hd s h).2)
  have h : Cauchy (𝓝[<] b) := cauchy_nhds.mono nhdsWithin_le_nhds
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩)
  intro ε he
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp hl.uniformContinuousOn ε he
  obtain ⟨S,hS,hsmall⟩ := (Metric.cauchy_iff.mp h).2 δ hδ
  refine ⟨y '' (S ∩ Ico 0 b),image_mem_map (inter_mem hS (Ico_mem_nhdsLT hb)),?_⟩
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
  exact hu s hs.2 t ht.2 (hsmall s hs.1 t ht.1)

/-- Splice an open-ended solution to a fresh local solution at its limit.
The equation and continuity of the vector field give the missing derivative
from the left. The local solution supplies it from the right. -/
theorem splice_path [CompleteSpace E] (ho : IsOpen U)
    (hl : ∀ z ∈ U, ∃ K : ℝ≥0, ∃ S ∈ 𝓝 z, LipschitzOnWith K f S)
    (hb : 0 < b) {y : ℝ → E} (hi : y 0 = x₀)
    (hy : ∀ t ∈ Ico 0 b, y t ∈ U ∧ HasDerivAt y (f (y t)) t)
    {z : E} (hz : z ∈ U) (ht : Tendsto y (𝓝[<] b) (𝓝 z)) :
    ∃ a > b, ∃ x, Path f U x₀ a x := by
  obtain ⟨a,ha,w,hw,hw'⟩ := local_path ho hl hz
  let g := fun t => w (t-b)
  let x := fun t => if t < b then y t else g t
  have left (t : ℝ) (h : t < b) : x t = y t := if_pos h
  have right (t : ℝ) (h : b ≤ t) : x t = g t := if_neg (not_lt.mpr h)
  have hg (t : ℝ) (h : t ∈ Icc b (b+a)) : g t ∈ U ∧ HasDerivAt g (f (g t)) t := by
    obtain ⟨hm,hd⟩ := hw' (t-b) ⟨sub_nonneg.mpr h.1,by linarith [h.2]⟩
    refine ⟨hm,?_⟩
    simpa only [one_smul] using hd.scomp t ((hasDerivAt_id' t).sub_const b)
  have hleft (s : ℝ) (hs : s ∈ Ico 0 b) : x s ∈ U ∧ HasDerivAt x (f (x s)) s := by
    rw [left s hs.2]
    refine ⟨(hy s hs).1,(hy s hs).2.congr_of_eventuallyEq ?_⟩
    filter_upwards [gt_mem_nhds hs.2] with r hr using left r hr
  have he : x b = z := by rw [right b le_rfl]; simp only [g,sub_self,hw]
  have hc : ContinuousAt f z := by
    obtain ⟨L,S,hS,hL⟩ := hl z hz
    exact (hL.continuousOn _ (mem_of_mem_nhds hS)).continuousAt hS
  have hd : HasDerivWithinAt x (f z) (Iic b) b := by
    apply hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ico 0 b) _ _ (Ico_mem_nhdsLT hb)
    · apply (hc.tendsto.comp ht).congr'
      filter_upwards [Ico_mem_nhdsLT hb] with s hs
      simp only [Function.comp_apply, (hleft s hs).2.deriv,left s hs.2]
    · exact fun s hs => (hleft s hs).2.differentiableAt.differentiableWithinAt
    · rw [ContinuousWithinAt,he,nhdsWithin_Ico_eq_nhdsLT hb]
      exact ht.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (left s hs).symm)
  refine ⟨b+a,lt_add_of_pos_right _ ha,x,by rw [left 0 hb,hi],fun s hs => ?_⟩
  rcases lt_trichotomy s b with h|rfl|h
  · exact hleft s ⟨hs.1,h⟩
  · rw [he]
    have hr := (hg _ ⟨le_rfl,hs.2⟩).2
    rw [← right _ le_rfl,he] at hr
    have hr' : HasDerivWithinAt x (f z) (Ici s) s :=
      hr.hasDerivWithinAt.congr_of_mem right left_mem_Ici
    exact ⟨hz,by simpa using hd.union hr'⟩
  · rw [right s h.le]
    obtain ⟨hm,hh⟩ := hg s ⟨h.le,hs.2⟩
    refine ⟨hm,hh.congr_of_eventuallyEq ?_⟩
    filter_upwards [lt_mem_nhds h] with r hr using right r (le_of_lt hr)

/-- Uniqueness lets us take the union of compatible local solutions up to
the supremum of reachable times. A limit in U then gives a strictly later
reachable time, even if the supremum itself was not known to be reachable. -/
theorem continue_path [CompleteSpace E] (hT : 0 ≤ T) (ho : IsOpen U)
    (hl : ∀ z ∈ U, ∃ K : ℝ≥0, ∃ S ∈ 𝓝 z, LipschitzOnWith K f S)
    (hi : x₀ ∈ U)
    (he : ∀ b ∈ Ioc 0 T, ∀ y : ℝ → E, y 0 = x₀ →
      (∀ t ∈ Ico 0 b, y t ∈ U ∧ HasDerivAt y (f (y t)) t) →
      ∃ z ∈ U, Tendsto y (𝓝[<] b) (𝓝 z)) :
    ∃ x, Path f U x₀ T x := by
  classical
  obtain ⟨a,ha,w,hw⟩ := local_path ho hl hi
  have cut {d c : ℝ} {x : ℝ → E} (hx : Path f U x₀ c x) (h : d ≤ c) : Path f U x₀ d x :=
    ⟨hx.1,fun t ht => hx.2 t ⟨ht.1,ht.2.trans h⟩⟩
  let A := {c : ℝ | c ∈ Icc 0 T ∧ ∃ x, Path f U x₀ c x}
  have hm : min a T ∈ A := ⟨⟨le_min ha.le hT,min_le_right _ _⟩,w,cut hw (min_le_left _ _)⟩
  have hu : T ∈ upperBounds A := fun _ hc => hc.1.2
  have hA : BddAbove A := ⟨T,hu⟩
  let B := sSup A
  have ht : B ≤ T := csSup_le ⟨_,hm⟩ hu
  by_cases h : T ≤ a
  · exact ⟨w,cut hw h⟩
  have hb : 0 < B := (lt_min ha (ha.trans (not_le.mp h))).trans_le (le_csSup hA hm)
  have reach (s : ℝ) (hs : s < B) : ∃ x : ℝ → E, ∃ c > s, Path f U x₀ c x := by
    obtain ⟨c,hc,hsc⟩ := exists_lt_of_lt_csSup (s := A) ⟨_,hm⟩ hs
    obtain ⟨x,hx⟩ := hc.2
    exact ⟨x,c,hsc,hx⟩
  choose! x hx using reach
  let y := fun s => if s ≤ 0 then w s else x s s
  have agree {u : ℝ → E} {c : ℝ} (hu : Path f U x₀ c u) (s : ℝ)
      (hs : s ≤ c) (hsB : s < B) (hp : 0 < s) : y s = u s := by
    obtain ⟨d,hd,hxd⟩ := hx s hsB
    have hxy := path_unique hl (cut hxd hd.le) (cut hu hs)
    exact (if_neg (not_le.mpr hp)).trans (hxy (right_mem_Icc.mpr hp.le))
  have y0 : y 0 = x₀ := by simp [y,hw.1]
  have hy (t : ℝ) (h : t ∈ Ico 0 B) : y t ∈ U ∧ HasDerivAt y (f (y t)) t := by
    rcases h.1.eq_or_lt with h0|hp
    · subst t
      rw [y0,← hw.1]
      refine ⟨(hw.2 0 (left_mem_Icc.mpr ha.le)).1,(hw.2 0 (left_mem_Icc.mpr ha.le)).2.congr_of_eventuallyEq ?_⟩
      filter_upwards [gt_mem_nhds ha,gt_mem_nhds hb] with s hs hsB
      by_cases hs0 : s ≤ 0
      · exact if_pos hs0
      · exact agree hw s (le_of_lt hs) hsB (not_le.mp hs0)
    · obtain ⟨c,hc,hd⟩ := hx t h.2
      have hh := hd.2 t ⟨hp.le,hc.le⟩
      rw [agree hd t hc.le h.2 hp]
      refine ⟨hh.1,hh.2.congr_of_eventuallyEq ?_⟩
      filter_upwards [Ioo_mem_nhds hp hc,gt_mem_nhds h.2] with s hs hsB
      exact agree hd s hs.2.le hsB hs.1
  obtain ⟨z,hz,hlim⟩ := he B ⟨hb,ht⟩ y y0 hy
  obtain ⟨c,hc,u,hc'⟩ := splice_path ho hl hb y0 hy hz hlim
  rcases le_total T c with htc|hct
  · exact ⟨u,cut hc' htc⟩
  · have hm' : c ∈ A := ⟨⟨(hb.trans hc).le,hct⟩,u,hc'⟩
    exact (not_le.mpr hc (le_csSup hA hm')).elim

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.deriv_limit
#print axioms Kasumi.FreeBoundary.Medium.splice_path
#print axioms Kasumi.FreeBoundary.Medium.continue_path
