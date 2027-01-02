import medium_tail_ritz
import medium_limit

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Tail
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open Global
open scoped RealInnerProductSpace NNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open EvolveMotion
variable [CompleteSpace H] {S : System H} {q v : H}
    {T : ℝ} {x y : ℝ → State H}

def reduced (S : System H) (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (z : State H) : State H :=
  (z.2.1, ritz S V (acceleration S z), changes S z.2.1 z.2.2)

def growth (S : System H) := max 1 (ritzFactor S)

theorem reduced_lip {K : ℝ≥0} {U : Set (State H)} (h : LipschitzOnWith K (field S) U)
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] :
    LipschitzOnWith (growth S * K) (reduced S V) U := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [NNReal.coe_mul,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.dist_le_mul x hx y hy) (growth S).coe_nonneg)
  have hl : (1:ℝ) ≤ growth S := by simp [growth]
  have hb (a : ℝ) (ha : 0 ≤ a) : a ≤ (growth S : ℝ) * a := le_mul_of_one_le_left ha hl
  simp only [field,reduced,Prod.dist_eq,mul_max_of_nonneg _ _ (growth S).coe_nonneg]
  refine max_le_max (hb _ dist_nonneg) (max_le_max ?_ ?_)
  · exact ((ritz_lip S V).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_right
    (NNReal.coe_le_coe.mpr (show ritzFactor S ≤ growth S from le_max_right ..)) dist_nonneg)
  · repeat
      first | exact hb _ dist_nonneg | refine max_le_max ?_ ?_

theorem field_gap (V : Submodule ℝ H) [FiniteDimensional ℝ V] (z : State H)
    {b : H} (hb : b ∈ V) :
    dist (field S z) (reduced S V z) ≤ (ritzFactor S : ℝ) * dist b (acceleration S z) := by
  have h := mul_nonneg (ritzFactor S).coe_nonneg (dist_nonneg (x:=b) (y:=acceleration S z))
  rw [dist_comm]
  simp only [field,reduced,Prod.dist_eq,dist_self]
  exact max_le h (max_le (ritz_error S V _ hb) h)

/-- A finite set of velocity-space vectors suffices on a whole compact time
interval. Every finite superspace works, even without a countable ambient basis. -/
theorem reduced_limit (hT : 0 ≤ T) (hy : Weak S q v T y) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Set H, F.Finite ∧ q ∈ F ∧ v ∈ F ∧
      ∀ (V : Submodule ℝ H) [FiniteDimensional ℝ V], F ⊆ (V : Set H) →
        ∃ x, Path (reduced S V) (valid S) (start q v) T x ∧
          ∀ t ∈ Icc 0 T, dist (x t) (y t) ≤ ε ∧
            dist (reduced S V (x t)) (field S (y t)) ≤ ε := by
  have hp := weak_iff.mp hy
  have hc : ContinuousOn y (Icc 0 T) := fun t ht =>
    (hp.2 t ht).2.continuousAt.continuousWithinAt
  obtain ⟨R,K,U,hR,hU,hl,hs⟩ := compact_lip (isCompact_Icc.image_of_continuousOn hc)
    (open_valid S) (image_subset_iff.mpr fun t ht => (hp.2 t ht).1) (field_lip S)
  have ha : ContinuousOn (fun t => acceleration S (y t)) (Icc 0 T) :=
    fun t ht => ((field_lip S _ (hp.2 t ht).1).at_continuous.comp_continuousWithinAt
      (hc t ht)).snd.fst
  let D : ℝ := ritzFactor S
  let L := growth S * K
  let C := max 1 (gronwallBound 0 L D T)
  have hC : 0 < C := lt_max_of_lt_left one_pos
  have hd : 0 ≤ D := (ritzFactor S).coe_nonneg
  have hL : 0 ≤ (L:ℝ) := L.coe_nonneg
  let B := min R (ε / ((L:ℝ) + D + 1))
  have hB : 0 < B := lt_min hR (div_pos hε (by positivity))
  have hbε := (le_div_iff₀' (show 0 < (L:ℝ) + D + 1 by positivity)).mp
    (show B ≤ ε / ((L:ℝ) + D + 1) from min_le_right ..)
  let r := B / C
  have hr : 0 < r := div_pos hB hC
  have hrB : r ≤ B := div_le_self hB.le (le_max_left ..)
  obtain ⟨A,_,hf,hcover⟩ := (isCompact_Icc.image_of_continuousOn ha).finite_cover_balls hr
  refine ⟨insert q (insert v A),(hf.insert v).insert q,mem_insert ..,mem_insert_of_mem _ (mem_insert ..),?_⟩
  intro V _ hV
  have gap (t : ℝ) (ht : t ∈ Icc 0 T) :
      dist (field S (y t)) (reduced S V (y t)) ≤ r * D := by
    obtain ⟨b,hb,ht'⟩ := mem_iUnion₂.mp
      (hcover (mem_image_of_mem (fun s => acceleration S (y s)) ht))
    have hv : b ∈ V := hV (mem_insert_of_mem _ (mem_insert_of_mem _ hb))
    refine (field_gap V (y t) hv).trans ?_
    rw [mul_comm r,dist_comm]
    exact mul_le_mul_of_nonneg_left (Metric.mem_ball.mp ht').le hd
  have approx : Approx (fun _ => reduced S V) 0 T y (fun s => field S (y s)) (r*D) :=
    ⟨hc,fun t ht => (hp.2 t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt,
      fun t ht => gap t (Ico_subset_Icc_self ht)⟩
  have hg : gronwallBound 0 L (r*D) T ≤ B := by
    rw [bound_scale]
    apply le_trans (mul_le_mul_of_nonneg_left (show gronwallBound 0 L D T ≤ C from
      le_max_right _ _) hr.le)
    exact (div_mul_cancel₀ _ hC.ne').le
  have hb := tube_bound (le_refl (0:ℝ)) (mul_nonneg hr.le hd) hg
  obtain ⟨x,hx,he⟩ := tube_path hT hR (reduced_lip hl V) approx
    (fun t ht => hs _ (mem_image_of_mem y ht))
    (x₀:=start q v) (δ:=0) (by rw [hp.1,dist_self])
    (fun t ht => (hb t ht).trans (min_le_left ..))
  refine ⟨x,⟨hx.1,fun t ht => ⟨hU (hx.2 t ht).1,(hx.2 t ht).2⟩⟩,fun t ht => ?_⟩
  have hxy := (he t ht).trans (hb t ht)
  have hb1 := mul_nonneg hL hB.le
  have hb2 := mul_nonneg hd hB.le
  refine ⟨hxy.trans (by linarith only [hbε,hb1,hb2]),?_⟩
  have hyu := hs _ (mem_image_of_mem y ht) (Metric.mem_closedBall_self hR.le)
  apply (dist_triangle _ (reduced S V (y t)) _).trans
  refine (add_le_add ((reduced_lip hl V).dist_le_mul _ (hx.2 t ht).1 _ hyu)
    ((dist_comm ..).le.trans (gap t ht))).trans ?_
  apply (add_le_add (mul_le_mul_of_nonneg_left hxy hL) (mul_le_mul_of_nonneg_right hrB hd)).trans
  linarith only [hbε,hB]

end Kasumi.FreeBoundary.Medium.Tail
end
#print axioms Kasumi.FreeBoundary.Medium.Tail.reduced_lip
#print axioms Kasumi.FreeBoundary.Medium.Tail.field_gap
#print axioms Kasumi.FreeBoundary.Medium.Tail.reduced_limit
