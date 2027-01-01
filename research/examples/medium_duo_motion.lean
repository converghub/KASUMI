import medium_duo_center
import medium_physical

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

def Side (I : Inertia duoKernel lake) (y : State Duo) : Prop :=
  let q := y.1
  let v := y.2.1
  if I.weight ≤ mass1 lake - mass0 lake then 1 < q 0 + q 1 ∧ 0 < v 0 + v 1
  else q 0 + q 1 < 1 ∧ v 0 + v 1 < 0

def Split (I : Inertia duoKernel lake) (y : State Duo) : Prop :=
  Side I y ∧ y.1 0 + 2*y.1 1 < 2 ∧ y.2.1 0 + 2*y.2.1 1 < 0 ∧
    ∀ i, readout (channel i) y.2.1 ≠ 0

variable (I : Inertia duoKernel lake) {x : ℝ → State Duo}
  (hx : ∀ t, 0 ≤ t → Weak (twin I) (vec2 0 1) 0 t x)

include hx in
theorem departing : ∀ᶠ t in 𝓝[>] (0:ℝ), Split I (x t) := by
  let q := fun t => (x t).1
  let v := fun t => (x t).2.1
  let a := acceleration (twin I) (start (vec2 0 1) 0)
  have hz := (hx 0 le_rfl).1
  have hq : ∀ t, 0 ≤ t → HasDerivAt q (v t) t :=
    fun t h => ((hx t h).2 t (right_mem_Icc.mpr h)).2.1
  have hv : v 0 = 0 := by unfold v; rw [hz]; rfl
  have hd : HasDerivAt v a 0 := by
    unfold a
    rw [← hz]
    exact first_rate (second_rate (((weak_iff.mp (hx 0 le_rfl)).2 0 ⟨le_rfl,le_rfl⟩).2))
  have hk := add_pos lake_stiffness.1 lake_stiffness.2
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), Side I (x t) := by
    rcases lt_trichotomy I.weight (mass1 lake - mass0 lake) with hl|he|hg
    · have h : 0 < ⟪vec2 1 1,a⟫ := by
        rw [vec2_work,one_mul,one_mul,show a = _ from twin_start I]
        exact (initial_center I hk).mpr hl
      simpa only [Side,if_pos hl.le,q,v,vec2_work,hz,start,vec2_zero,vec2_one,
        one_mul,zero_add] using response_pos hq hv hd _ h
    · simpa only [Side,if_pos he.le] using center_tie I hx he
    · have h : ⟪vec2 1 1,a⟫ < 0 := by
        refine lt_of_le_of_ne (le_of_not_gt ?_) ?_
        · rw [vec2_work,one_mul,one_mul,show a = _ from twin_start I]
          exact fun he => (not_le.mpr hg) ((initial_center I hk).mp he).le
        · intro he
          linarith only [hg,(initial_readout_zero I 1).mp he]
      simpa only [Side,if_neg (not_le.mpr hg),q,v,vec2_work,hz,start,vec2_zero,vec2_one,
        one_mul,zero_add,mul_one] using response hq hv hd _ h
  have he : ⟪vec2 1 2,a⟫ < 0 := by
    rw [vec2_work,one_mul,show a = _ from twin_start I]
    exact initial_edge I hk
  have hs : ⟪vec2 0 1,a⟫ < 0 := by
    rw [vec2_work,zero_mul,zero_add,one_mul,show a = _ from twin_start I,invert2,vec2_one,
      mul_zero,sub_zero]
    apply div_neg_of_neg_of_pos _ (det_pos lake I)
    exact mul_neg_of_pos_of_neg (by linarith only [interior_ratio.1,interior_ratio.2,I.nonneg])
      (neg_neg_of_pos hk)
  filter_upwards [hh,response hq hv hd _ he,inclusion_motion I hx,response hq hv hd _ hs]
    with t ht ht' hi hs'
  simp only [q,v,vec2_work,hz,start,vec2_zero,vec2_one,one_mul,zero_add,mul_one] at ht'
  refine ⟨ht,ht'.1,ht'.2,fun i => ?_⟩
  fin_cases i
  · change readout (vec2 1 1) (x t).2.1 ≠ 0
    rw [← readout_eq,vec2_work,one_mul,one_mul]
    unfold Side at ht
    split at ht
    · exact ht.2.ne'
    · exact ht.2.ne
  · change readout (vec2 1 2) (x t).2.1 ≠ 0
    rw [← readout_eq,vec2_work,one_mul]
    exact ht'.2.ne
  · exact hi
  · change readout (vec2 0 1) (x t).2.1 ≠ 0
    rw [← readout_eq]
    exact hs'.2.ne

def Five (z : Book) := (∀ i, 0 < z.1 i) ∧ 0 < z.2.1

include hx in
theorem five_forever {t : ℝ} (ht : 0 < t) : Five (x t).2.2 := by
  obtain ⟨r,hr,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (departing I hx)
  change 0 < r at hr
  let b := min t (r/2)
  have hb : 0 < b := lt_min ht (by linarith)
  have hbt : b ≤ t := min_le_left _ _
  have good (s) (hs : s ∈ Ioo 0 b) : Split I (x s) :=
    hu ⟨hs.1,hs.2.trans_le ((min_le_right _ _).trans (by linarith))⟩
  have hd (s) (hs : s ∈ Icc 0 t) :=
    ((weak_iff.mp (hx t ht.le)).2 s hs).2.congr_deriv (twin_field I (x s))
  have ht' : t ∈ Icc (0:ℝ) t := right_mem_Icc.mpr ht.le
  have hb' : b ∈ Icc (0:ℝ) t := ⟨hb.le,hbt⟩
  have grow {y d : ℝ → ℝ} (hz : y 0 = 0) (h : ∀ s ∈ Icc 0 t, HasDerivAt y (d s) s)
      (hn : ∀ s, 0 ≤ d s) (hp : ∀ s ∈ Ioo 0 b, 0 < d s) : 0 < y t :=
    (rises hb hz (fun s hs => h s ⟨hs.1,hs.2.trans hbt⟩) hp).trans_le
      (grows (d:=d) (fun s hs => ⟨h s hs,hn s⟩) hb' ht' hbt)
  constructor
  · intro i
    refine grow (y:=fun s => (x s).2.2.1 i)
      (d:=fun s => (1+max (heat (x s).2.2) 0)*(readout (channel i) (x s).2.1)^2)
      (by simp [(hx _ le_rfl).1,start])
      (fun s hs => hasDerivAt_pi.mp (first_rate (second_rate (second_rate (hd s hs)))) i)
      (fun s => by positivity) (fun s hs => ?_)
    exact mul_pos (by positivity) (sq_pos_of_ne_zero ((good s hs).2.2.2 i))
  · refine grow (y:=fun s => (x s).2.2.2.1)
      (d:=fun s => Reaction.heat (-readout (vec2 1 2) (x s).2.1))
      (by simp [(hx _ le_rfl).1,start])
      (fun s hs => first_rate (second_rate (second_rate (second_rate (hd s hs)))))
      (fun _ => Reaction.heat_nonneg _) (fun s hs => ?_)
    change 0 < Reaction.heat (-readout (vec2 1 2) (x s).2.1)
    rw [← readout_eq,vec2_work,one_mul]
    exact Reaction.heat_strict (neg_pos.mpr (good s hs).2.2.1)

open Reaction in
theorem edge_shock {y : State Duo} (h : Split I y) :
    let r := -(y.2.1 0 + 2*y.2.1 1)
    let L := upstream 0 0 0
    let R := downstream 0 0 0 r (neg_pos.mpr h.2.2.1).le
    let D := 0 - mach r
    1 < mach r ∧ FrontHeat.Admissible pistonGas normal D L R ∧
    0 < FrontHeat.entropyFlux pistonGas normal D R - FrontHeat.entropyFlux pistonGas normal D L ∧
    FrontHeat.shock pistonGas normal D L R = (changes (twin I) y.2.1 y.2.2).2.1 := by
  have hp := neg_pos.mpr h.2.2.1
  obtain ⟨ha,_,hc,_,he⟩ := Sweep.compression_traces 0 0 0 hp
  refine ⟨mach_strict hp,ha,he,hc.trans ?_⟩
  simp [changes,twin,Port.shock,probe,vec2_zero,vec2_one,mul_comm]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.departing
#print axioms Kasumi.FreeBoundary.Medium.five_forever
#print axioms Kasumi.FreeBoundary.Medium.edge_shock
