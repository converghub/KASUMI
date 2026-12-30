import ImpactCoarseBand

/-! Attainment on a genuine physical mesh. For every sufficiently
small width one three-cell partition achieves the upper bound over
all finite partitions whose mixed cells fit in one band. -/
noncomputable section
namespace Kasumi.Impact.Coarse
open Coupled Wedge Film MeasureTheory Finset

def singleBand (f : Frame) (l x r H : ℝ) : Set ℝ :=
  {v | ∃ (n : ℕ) (m : Fin n → Measure Vec) (a b : ℝ),
    slab l r = ∑ i, m i ∧ a ≤ x ∧ x ≤ b ∧ b-a ≤ H ∧
    (∀ i, InBand x a b (m i)) ∧ v = ∑ i, variance f (m i) 0}

def three (l a b r : ℝ) : Fin 3 → Measure Vec := ![slab l a,slab a b,slab b r]

variable {f : Frame} {D : Front} {l a x b r H : ℝ}

theorem three_partition (hl : l ≤ a) (ha : a ≤ x) (hb : x ≤ b) (hr : b ≤ r) :
    slab l r = ∑ i, three l a b r i ∧ ∀ i, InBand x a b (three l a b r i) := by
  constructor
  · rw [Fin.sum_univ_three,slab_join (hl.trans (ha.trans hb)) hr,slab_join hl (ha.trans hb)]
    rfl
  intro i
  fin_cases i
  · exact Or.inl ((slab_ae l a).mono fun _ h => h.2.1.trans ha)
  · exact Or.inr (Or.inr ((slab_ae a b).mono fun _ h => ⟨h.1.le,h.2.1⟩))
  exact Or.inr (Or.inl ((slab_ae b r).mono fun _ h => hb.trans_lt h.1))

theorem actual_split (hm : Moments f (slab l r)) (hc : Cut f (slab l r) 0 D (Plane x))
    (hl : l ≤ a) (ha : a ≤ x) (hb : x ≤ b) (hr : b ≤ r) :
    (∑ i, variance f (three l a b r i) 0) = jumpCost D (x-a) (b-x) := by
  obtain ⟨hp,hs⟩ := three_partition hl ha hb hr
  refine le_antisymm (band_cost hm hc hp ha hb hs) ?_
  have he := slab_mono hl hr
  have hv := cut_variance (moments_mono hm he) (cut_mono hc he)
  rw [(slab_cut_volumes ha hb).1,(slab_cut_volumes ha hb).2] at hv
  rw [←hv]
  exact single_le_sum (f := fun i => variance f (three l a b r i) 0)
    (fun i _ => variance_nonneg (moments_piece hm hp i) 0) (mem_univ 1)

theorem sharp_mesh (hm : Moments f (slab l r)) (hc : Cut f (slab l r) 0 D (Plane x))
    (hh : 0 < H) (hl : H ≤ x-l) (hr : H ≤ r-x) :
    IsGreatest (singleBand f l x r H) (peak D * H) := by
  constructor
  · obtain ⟨hp,hq,hs,_⟩ := optimal_split D H hh
    let a := x - leftOpt D H
    let b := x + rightOpt D H
    have ha : a ≤ x := sub_le_self _ hp.le
    have hb : x ≤ b := le_add_of_nonneg_right hq.le
    have hw : l ≤ a := by unfold a; linarith only [hl,hs,hq]
    have he : b ≤ r := by unfold b; linarith only [hr,hs,hp]
    obtain ⟨h₀,h₁⟩ := three_partition hw ha hb he
    refine ⟨3,three l a b r,a,b,h₀,ha,hb,by unfold a b; linarith only [hs],h₁,?_⟩
    rw [actual_split hm hc hw ha hb he]
    unfold a b
    rw [sub_sub_cancel,add_sub_cancel_left,peak_attained D hh]
  rintro v ⟨n,m,a,b,hp,ha,hb,hw,hs,rfl⟩
  exact (common_band_bound hm hc hp ha hb hs).trans (mul_le_mul_of_nonneg_left hw
    (peak_nonneg D))

variable (d : Setup) {S : Stack} (w : Window S) (i j : Bool) {t : ℝ}

theorem incident_sharp (h : S.Oriented) (ht : w.start < t) (he : t < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℝ, 0 < H → H ≤ ε →
      IsGreatest (singleBand (stateAt d w i j t) w.left (S.gas.s*t) 0 H)
        (peak (compressionFront S.gas) * H) := by
  have hl := w.initial.trans_lt (mul_lt_mul_of_pos_left ht S.gas.speed_pos)
  have hr := mul_neg_of_pos_of_neg S.gas.speed_pos he
  have hc := gas_layer d w i j h ⟨ht.le,he.le⟩
  exact ⟨_,lt_min (sub_pos.mpr hl) (sub_pos.mpr hr),fun _ hh hs =>
    sharp_mesh hc.moments hc.cut hh (le_min_iff.mp hs).1 (le_min_iff.mp hs).2⟩

theorem water_sharp (h : S.Oriented) (ht : 0 < t) (he : t < S.arrive) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℝ, 0 < H → H ≤ ε →
      IsGreatest (singleBand (stateAt d w i j t) (S.water.v*t) (S.water.s*t) S.depth H)
        (peak (compressionFront S.water) * H) := by
  have hl := mul_lt_mul_of_pos_right S.water.faster ht
  have hr := (mul_lt_mul_of_pos_left he S.water.speed_pos).trans_eq S.timing
  have hc := liquid_layer d w i j h ht he.le
  exact ⟨_,lt_min (sub_pos.mpr hl) (sub_pos.mpr hr),fun _ hh hs =>
    sharp_mesh hc.moments hc.cut hh (le_min_iff.mp hs).1 (le_min_iff.mp hs).2⟩

theorem steel_sharp (h : S.Oriented) (ht : S.arrive < t) (he : t < w.finish) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ H : ℝ, 0 < H → H ≤ ε →
      IsGreatest (singleBand (stateAt d w i j t) (solidEdge S t) (solidTip S t) w.right H)
        (peak (plateFront S h) * H) := by
  have hl : solidEdge S t < solidTip S t :=
    add_lt_add_left (mul_lt_mul_of_pos_right h (sub_pos.mpr ht)) _
  have hr : solidTip S t < w.right :=
    (add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right he _) S.solid.speed) _).trans_le
      w.final
  have hc := plate_layer d w i j h ht he.le
  exact ⟨_,lt_min (sub_pos.mpr hl) (sub_pos.mpr hr),fun _ hh hs =>
    sharp_mesh hc.moments hc.cut hh (le_min_iff.mp hs).1 (le_min_iff.mp hs).2⟩

end Kasumi.Impact.Coarse
#print axioms Kasumi.Impact.Coarse.three_partition
#print axioms Kasumi.Impact.Coarse.actual_split
#print axioms Kasumi.Impact.Coarse.sharp_mesh
#print axioms Kasumi.Impact.Coarse.incident_sharp
#print axioms Kasumi.Impact.Coarse.water_sharp
#print axioms Kasumi.Impact.Coarse.steel_sharp
