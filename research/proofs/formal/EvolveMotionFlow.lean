import EvolveMotion
import Mathlib.Analysis.ODE.PicardLindelof

/-! Existence on any finite interval by subdivision. No spatial bound on
the velocity is assumed. Every time slice is an ambient homeomorphism. -/
noncomputable section
namespace Kasumi.EvolveMotion
open Set Metric Real Filter
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b c t : ℝ} {K : ℝ≥0} {v : ℝ → E → E} {x y : ℝ → E}

def Temporal (v : ℝ → E → E) (a b : ℝ) : Prop :=
  ∀ p, ContinuousOn (fun s => v s p) (Icc a b)

/-- Matching exact pieces have the same velocity at the join. -/
theorem splice (hac : a ≤ c) (hcb : c ≤ b)
    (hx : Track v a c x) (hy : Track v c b y) (hc : x c = y c) :
    ∃ z, z a = x a ∧ z b = y b ∧ Track v a b z := by
  let z := fun s => if s ≤ c then x s else y s
  have hl (s : ℝ) (hs : s ∈ Icc a c) : z s = x s := if_pos hs.2
  have hr (s : ℝ) (hs : s ∈ Icc c b) : z s = y s := by
    rcases eq_or_lt_of_le hs.1 with he|ht
    · subst s
      exact (hl c (right_mem_Icc.mpr hac)).trans hc
    exact if_neg (not_le.mpr ht)
  have left : Track v a c z := by
    intro s hs
    rw [hl s hs]
    exact (hx s hs).congr hl (hl s hs)
  have right : Track v c b z := by
    intro s hs
    rw [hr s hs]
    exact (hy s hs).congr hr (hr s hs)
  refine ⟨z, hl a (left_mem_Icc.mpr hac), hr b (right_mem_Icc.mpr hcb), ?_⟩
  intro s hs
  rcases lt_trichotomy s c with h|h|h
  · apply (left s ⟨hs.1, h.le⟩).mono_of_mem_nhdsWithin
    exact mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds h))
      (fun _ hu => ⟨hu.1.1, le_of_lt hu.2⟩)
  · subst s
    rw [← Icc_union_Icc_eq_Icc hac hcb]
    exact (left c (right_mem_Icc.mpr hac)).union (right c (left_mem_Icc.mpr hcb))
  apply (right s ⟨h.le, hs.2⟩).mono_of_mem_nhdsWithin
  exact mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds h))
    (fun _ hu => ⟨le_of_lt hu.2, hu.1.2⟩)

section Existence
variable [CompleteSpace E]

/-- Bound the speed on a ball centered at the initial position using
only temporal continuity there and the spatial Lipschitz constant. -/
theorem short_track (hab : a ≤ b) (hv : Spatial v K a b) (ht : Temporal v a b)
    (hlen : 2 * K * (b-a) ≤ 1) (p : E) :
    ∃ x, x a = p ∧ Track v a b x := by
  obtain ⟨M, hm⟩ := isCompact_Icc.bddAbove_image (ht p).norm
  have bound (s : ℝ) (hs : s ∈ Icc a b) : ‖v s p‖ ≤ M := hm ⟨s, hs, rfl⟩
  have hm0 := (norm_nonneg _).trans (bound a (left_mem_Icc.mpr hab))
  have hba := sub_nonneg.mpr hab
  have hpl : IsPicardLindelof v a a b p K (2 * M * (b-a)) (2 * M) := by
    refine ⟨left_mem_Icc.mpr hab, by positivity, fun s hs => (hv s hs).lipschitzOnWith,
      fun q _ => ht q, ?_, ?_⟩
    · intro s hs q hq
      have hdist := ((hv s hs).dist_le_mul q p).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall.mp hq) K.coe_nonneg)
      rw [dist_eq_norm] at hdist
      linarith only [bound s hs, norm_sub_norm_le (v s q) (v s p), hdist,
        mul_le_mul_of_nonneg_right hlen hm0]
    rw [sub_self, max_eq_left hba]
  exact hpl.exists_forall_hasDerivWithinAt_Icc_eq p

/-- There is no short-time restriction after repeated bisection. -/
theorem exists_track (hab : a ≤ b) (hv : Spatial v K a b) (ht : Temporal v a b) (p : E) :
    ∃ x, x a = p ∧ Track v a b x := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * K * (b-a)) (show (1:ℝ) < 2 by norm_num)
  induction n generalizing a b p with
  | zero =>
    rw [pow_zero] at hn
    exact short_track hab hv ht hn.le p
  | succ n ih =>
    let c := (a+b)/2
    have hac : a ≤ c := by unfold c; linarith
    have hcb : c ≤ b := by unfold c; linarith
    rw [pow_succ] at hn
    obtain ⟨x, hxa, hx⟩ := ih hac (fun s hs => hv s (Icc_subset_Icc_right hcb hs))
      (fun q => (ht q).mono (Icc_subset_Icc_right hcb)) p (by unfold c; linarith only [hn])
    obtain ⟨y, hyc, hy⟩ := ih hcb (fun s hs => hv s (Icc_subset_Icc_left hac hs))
      (fun q => (ht q).mono (Icc_subset_Icc_left hac)) (x c) (by unfold c; linarith only [hn])
    obtain ⟨z, hza, _, hz⟩ := splice hac hcb hx hy hyc.symm
    exact ⟨z, hza.trans hxa, hz⟩

/-- Terminal positions can also be prescribed, by solving in reverse time. -/
theorem exists_terminal_track (hab : a ≤ b) (hv : Spatial v K a b)
    (ht : Temporal v a b) (p : E) : ∃ x, x b = p ∧ Track v a b x := by
  have hm : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) :=
    fun _ hs => ⟨le_neg.mp hs.2, neg_le.mp hs.1⟩
  have hr : Temporal (reversed v) (-b) (-a) :=
    fun q => ((ht q).comp continuousOn_neg hm).neg
  obtain ⟨x, hx, h⟩ := exists_track (neg_le_neg hab) (spatial_reverse hv) hr p
  refine ⟨x ∘ Neg.neg, hx, ?_⟩
  have he : reversed (reversed v) = v := by funext s q; simp [reversed]
  simpa only [he, neg_neg] using track_reverse h

end Existence

/-- An ambient material motion, with labels given by initial positions. -/
structure Motion (v : ℝ → E → E) (a b : ℝ) (X : E → ℝ → E) : Prop where
  init : ∀ p, X p a = p
  track : ∀ p, Track v a b (X p)

def slice (X : E → ℝ → E) (t : ℝ) : E → E := fun p => X p t

def stretch (K : ℝ≥0) (a t : ℝ) : ℝ≥0 := ⟨exp (K * (t-a)), exp_nonneg _⟩

variable {X : E → ℝ → E}

theorem exists_motion [CompleteSpace E] (hab : a ≤ b) (hv : Spatial v K a b)
    (ht : Temporal v a b) : ∃ X, Motion v a b X := by
  choose X hi hx using exists_track hab hv ht
  exact ⟨X, hi, hx⟩

theorem slice_lipschitz (hv : Spatial v K a b) (hx : Motion v a b X)
    (hs : t ∈ Icc a b) : LipschitzWith (stretch K a t) (slice X t) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  have h := forward hv (hx.track p) (hx.track q) hs
  rw [hx.init, hx.init, mul_comm] at h
  exact h

/-- A single continuous map of material position and time. -/
theorem joint_continuous (hv : Spatial v K a b) (hx : Motion v a b X) :
    ContinuousOn (Function.uncurry X) (univ ×ˢ Icc a b) := by
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith _ (stretch K a b)
    (fun p _ => (exact_track (hx.track p)).cont) ?_
  intro s hs
  have h : stretch K a s ≤ stretch K a b :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 _) K.coe_nonneg)
  exact ((slice_lipschitz hv hx hs).weaken h).lipschitzOnWith

theorem slice_bijective [CompleteSpace E] (hv : Spatial v K a b) (ht : Temporal v a b)
    (hx : Motion v a b X) (hs : t ∈ Icc a b) : Function.Bijective (slice X t) := by
  have hi : Function.Injective (fun p => X p a) := by
    intro p q hpq
    exact (hx.init p).symm.trans (hpq.trans (hx.init q))
  refine ⟨no_crossing hv hx.track hi hs, ?_⟩
  intro p
  have hu : Spatial v K a t := fun s h => hv s (Icc_subset_Icc_right hs.2 h)
  have hc : Temporal v a t := fun q => (ht q).mono (Icc_subset_Icc_right hs.2)
  obtain ⟨y, hy, h⟩ := exists_terminal_track hs.1 hu hc p
  have he := unique hu (restrict (hx.track (y a)) hs.2) h (hx.init (y a))
  exact ⟨y a, (he (right_mem_Icc.mpr hs.1)).trans hy⟩

theorem slice_homeomorph [CompleteSpace E] (hv : Spatial v K a b) (ht : Temporal v a b)
    (hx : Motion v a b X) (hs : t ∈ Icc a b) :
    ∃ H : E ≃ₜ E, ⇑H = slice X t ∧ LipschitzWith (stretch K a t) H ∧
      LipschitzWith (stretch K a t) H.symm := by
  let g := Equiv.ofBijective (slice X t) (slice_bijective hv ht hx hs)
  have hf : LipschitzWith (stretch K a t) g := slice_lipschitz hv hx hs
  have hi : LipschitzWith (stretch K a t) g.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    have h := backward hv (hx.track (g.symm p)) (hx.track (g.symm q)) hs
    rw [hx.init, hx.init] at h
    change dist _ _ ≤ dist (g (g.symm p)) (g (g.symm q)) * _ at h
    rw [g.apply_symm_apply, g.apply_symm_apply, mul_comm] at h
    exact h
  exact ⟨⟨g, hf.continuous, hi.continuous⟩, rfl, hf, hi⟩

/-- The transported material interface is precisely the topological
boundary of the transported volume, with no smoothness required of it. -/
theorem transport_frontier [CompleteSpace E] (hv : Spatial v K a b) (ht : Temporal v a b)
    (hx : Motion v a b X) (hs : t ∈ Icc a b) (A : Set E) :
    slice X t '' frontier A = frontier (slice X t '' A) := by
  obtain ⟨H, he, _, _⟩ := slice_homeomorph hv ht hx hs
  rw [← he]
  exact H.image_frontier A

end Kasumi.EvolveMotion
#print axioms Kasumi.EvolveMotion.splice
#print axioms Kasumi.EvolveMotion.short_track
#print axioms Kasumi.EvolveMotion.exists_track
#print axioms Kasumi.EvolveMotion.exists_terminal_track
#print axioms Kasumi.EvolveMotion.exists_motion
#print axioms Kasumi.EvolveMotion.slice_lipschitz
#print axioms Kasumi.EvolveMotion.joint_continuous
#print axioms Kasumi.EvolveMotion.slice_bijective
#print axioms Kasumi.EvolveMotion.slice_homeomorph
#print axioms Kasumi.EvolveMotion.transport_frontier
