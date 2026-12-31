import transport_components
import onset_slab
import transport_grid

/-! True bounds for both physical solutions and reconstructed fields. Wall attainment and finite brackets. -/
noncomputable section

namespace Kasumi.ComponentControl
open Set Filter Topology Coupled General MeasureTheory
open Ignition.Piecewise TransportBound TransportScale TransportTransition TransportEnvelope
open TransportPlateau


variable {C E D F I : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {g : Flow D F I} {z : Flow C E I} {l h : I} {b U Q δ ε ξ : ℝ}
  {c : C} {d : D} {x : X}

variable [Fintype D] [Fintype C] [Fintype I]

namespace Check

variable (k : Check g z l h b U Q δ ε ξ) (a : Carrier.Pair g l h b U)
    (s : Solution g) (hz : Trigger.tube b U Q ⊆ g.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε+ξ)

include k a s hz hd he

theorem nonnegative (hx : x ∈ Trigger.tube b U Q)
    (hc : x ∈ region (cut z.geo (Trigger.tube b U Q)) c) (i : Bool) :
    0 ≤ progress b z l h c i x := by
  have ht : arc b U x (x 0) ∈ region (cut z.geo (Trigger.tube b U Q)) c := by rwa [arc_here]
  have r := (k.traces a s hz hx).lower hd (level_range _ _ _ _) c i _ hx.1 ht
  rw [Function.comp_apply,arc_here] at r
  exact (lower_box hd (level_range _ _ _ _) (neg_nonpos.mpr he) hx.1).1.trans r

theorem ordered (hx : x ∈ Trigger.tube b U Q)
    (hc : x ∈ region (cut z.geo (Trigger.tube b U Q)) c) :
    0 < (z.field c l).e x ∧ (z.field c l).e x < (z.field c h).e x := by
  have m := k.nonnegative a s hz hd he hx hc false
  have n := k.cap false hc
  have p := k.cap true hc
  simp only [progress,Ignition.Piecewise.offset,Bool.false_eq_true,↓reduceIte] at m n p
  constructor <;> linarith only [m,n,p,Ignition.base_pos (b:=b) hx.1.1]

theorem saturated (hx : x ∈ Trigger.tube b U Q)
    (hc : x ∈ region (cut z.geo (Trigger.tube b U Q)) c) (i : Bool) :
    1/4 ≤ |progress b z l h c i x - Trigger.path b U Q δ x| ↔
      Trigger.wall b U Q x ∧ progress b z l h c i x = 1/4 := by
  refine ⟨fun m => ?_,fun p => by
    rw [p.2,Trigger.path_trace b U Q δ (.inr p.1),sub_zero,abs_of_pos (by norm_num)]⟩
  have r := k.nonnegative a s hz hd he hx hc i
  have n := k.cap i hc
  have p := Trigger.path_nonneg b U Q hd.1.le x
  have u := Trigger.path_le b U Q hd.2 x
  have e : 1/4 ≤ progress b z l h c i x - Trigger.path b U Q δ x := by
    rcases le_abs.mp m with g|g
    · exact g
    linarith only [g,u,r]
  refine ⟨?_,by linarith only [n,p,e]⟩
  rcases hx.1.1.eq_or_lt with t|t
  · have z₀ := k.initial c i x hx hc t.symm
    linarith only [p,e,z₀]
  rcases (Trigger.beta_bounds b U Q x).1.eq_or_lt with g|g
  · exact TransportGrid.wall_of_zero g.symm
  have po : 0 < Trigger.path b U Q δ x := by
    have d₀ := hd.1
    unfold Trigger.path Trigger.amp
    positivity
  linarith only [po,n,e]

theorem strict_wall (hw : FixedWall z l h b U Q) :
    ∃ R < (1:ℝ)/4, ∀ c i x, x ∈ Trigger.tube b U Q →
      x ∈ region (cut z.geo (Trigger.tube b U Q)) c →
      |progress b z l h c i x - Trigger.path b U Q δ x| ≤ R := by
  let W := Trigger.tube b U Q
  let A (c : C) := W ∩ region (cut z.geo W) c
  let f (c : C) (i : Bool) (x : X) := |progress b z l h c i x - Trigger.path b U Q δ x|
  let S := ⋃ c, ⋃ i, f c i '' A c
  have co : IsCompact S := isCompact_iUnion fun c => isCompact_iUnion fun i =>
    ((TransportGrid.tube_compact b U Q).inter_right (region_closed _ _)).image
      (((k.smooth c i).continuous.sub (Trigger.path_c1 b U Q δ).continuous).abs)
  have ins (c i x) (h : x ∈ W) (r : x ∈ region (cut z.geo W) c) : f c i x ∈ S :=
    mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨i,mem_image_of_mem _ ⟨h,r⟩⟩⟩
  have h := Trigger.terminal_mem b U Q
  obtain ⟨c₀,g⟩ := cut_fill k.sites k.zone k.cover h
  obtain ⟨R,r,u⟩ := co.exists_isMaxOn ⟨_,ins c₀ false _ h g⟩ continuousOn_id
  refine ⟨R,?_,fun c i x m e => u (ins c i x m e)⟩
  obtain ⟨d,v⟩ := mem_iUnion.mp r
  obtain ⟨i,y,⟨hy,cy⟩,rfl⟩ := mem_iUnion.mp v
  apply lt_of_not_ge
  intro t
  obtain ⟨w,e⟩ := (k.saturated a s hz hd he hy cy i).mp t
  have z₀ := hw d i y hy cy w
  linarith only [e,z₀]

end Check

end Kasumi.ComponentControl

namespace Kasumi.ComponentControl
open Set Filter Topology Coupled General MeasureTheory
open Ignition.Piecewise TransportBound TransportScale TransportTransition TransportEnvelope
open TransportPlateau


variable {C E D F I : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {g : Flow D F I} {z : Flow C E I} {l h : I} {b U Q δ ε ξ : ℝ}
  {c : C} {d : D} {x : X}

def ramp (x : X) := x 0 / 4

theorem ramp_smooth : ContDiff ℝ 1 ramp :=
  (contDiff_apply ℝ ℝ (0 : Slot)).div_const _

theorem ramp_rate (b U : ℝ) (x : X) : Carrier.rate b U ramp x = 1/4 := by
  have e : ramp ∘ arc b U x = fun t => t/4 := by
    funext t
    rw [Function.comp_apply,ramp,arc_time]
  have d := arc_value b U ramp_smooth x (x 0)
  rw [e,arc_here] at d
  exact d.unique ((hasDerivAt_id' (x 0)).div_const 4)

theorem ramp_defect (hd : δ ∈ Ioc (0:ℝ) (1/4)) (hx : x ∈ Trigger.tube b U Q) :
    |Carrier.rate b U ramp x - input b U Q δ ramp x| ≤ 1/4 := by
  rw [ramp_rate,input_eq,speed_level]
  have ha := level_range b U Q x
  have m := TransportGrid.source_limited hd ha hx.1 (ramp x)
  have n := source_nonneg hd ha hx.1 (ramp x)
  have r := mul_le_of_le_one_left (speed_range hx.1).1 ha.2
  unfold source flow at m n
  rw [abs_le]
  constructor <;> linarith only [n,m,r,(speed_range hx.1).2]

variable [Fintype D] [Fintype I] [DecidableEq I]

theorem attain_wall (a : Carrier.Pair g l h b U) (s : Solution g)
    (sites : ∀ d, MeasurableSet (g.geo.cell d))
    (hz : Trigger.tube b U Q ⊆ g.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) (hj : 0 ≤ ξ) (k : 1/4 ≤ ε+ξ) :
    ∃ z : Flow D F I, Check g z l h b U Q δ ε ξ ∧
      ∃ x ∈ Trigger.tube b U Q, Trigger.wall b U Q x ∧ x 0 = 1 ∧
        ∃ c, x ∈ region (cut z.geo (Trigger.tube b U Q)) c ∧
          ∀ i, |progress b z l h c i x-Trigger.path b U Q δ x| = 1/4 := by
  have h₀ : admissible g l h b U Q δ (ε+ξ) ramp :=
    (tube_rows a s ramp_smooth _ (input_cont _ _ _ _ ramp_smooth.continuous) hz).mpr
      fun _ hx => (ramp_defect hd hx).trans k
  have v := split_trial a s sites hz he hj ramp_smooth
    (fun x r => by rw [ramp,r,zero_div])
    (fun x hx => div_le_div_of_nonneg_right hx.1.2 (by norm_num))
    (fun x _ => by rw [ramp_rate];norm_num) h₀
  obtain ⟨y,hy,ht,hl⟩ := terminal_label b U Q (left_mem_Icc.mpr zero_le_one)
  have w := TransportGrid.wall_of_zero (b:=b) (U:=U) (Q:=Q) (x:=y)
    (by unfold level at hl; linarith only [hl])
  obtain ⟨c,hc⟩ := cut_fill v.sites v.zone v.cover hy
  refine ⟨_,v,y,hy,w,ht,c,hc,fun i => ?_⟩
  rw [progress_diagonal a,ramp,ht,Trigger.path_trace b U Q δ (.inr w),sub_zero,
    abs_of_pos (by norm_num)]

theorem attainable_iff (keepWall : Bool) (a : Carrier.Pair g l h b U) (s : Solution g)
    (sites : ∀ d, MeasurableSet (g.geo.cell d))
    (hz : Trigger.tube b U Q ⊆ g.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) (hj : 0 ≤ ξ) :
    (∃ z : Flow D F I, Check g z l h b U Q δ ε ξ ∧ (keepWall = true → FixedWall z l h b U Q) ∧
      ∃ c i x, x ∈ Trigger.tube b U Q ∧ x ∈ region (cut z.geo (Trigger.tube b U Q)) c ∧
        1/4 ≤ |progress b z l h c i x-Trigger.path b U Q δ x|) ↔
      keepWall = false ∧ 1/4 ≤ ε+ξ := by
  have g₀ := add_nonneg he hj
  constructor
  · rintro ⟨z,u,w,c,i,x,hx,hc,r⟩
    have b₀ := r.trans (u.estimate a s hz hd g₀ hx hc i)
    refine ⟨?_,(TransportGrid.forward_cap_iff hd g₀).mp
      ((TransportGrid.forward_ceiling hd g₀).antisymm b₀)⟩
    cases keepWall
    · rfl
    obtain ⟨R,r₀,t⟩ := u.strict_wall a s hz hd g₀ (w rfl)
    exact (not_le.mpr r₀ (r.trans (t c i x hx hc))).elim
  rintro ⟨rfl,v⟩
  obtain ⟨z,f,x,hx,_,_,c,hc,e⟩ := attain_wall a s sites hz hd he hj v
  exact ⟨z,f,by simp,c,false,x,hx,hc,(e false).ge⟩

end Kasumi.ComponentControl

namespace Kasumi.ComponentControl
open Set Filter Topology Coupled General MeasureTheory
open Ignition.Piecewise TransportBound TransportScale TransportTransition TransportEnvelope
open TransportPlateau


variable {C E D F I : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {g : Flow D F I} {z : Flow C E I} {l h : I} {b U Q δ ε ξ : ℝ}
  {c : C} {d : D} {x : X}

/-- Compare two internal energies, their caloric logarithms and the
local constitutive power. No global continuous extension of a trial
through a volume interface is chosen. -/
def Local (y : Flow D F I) (z : Flow C E I) (l h : I) (b U Q δ R : ℝ)
    (d : D) (c : C) (x : X) :=
  (∀ i, i = l ∨ i = h →
    |(z.field c i).e x - (y.field d i).e x| ≤ R ∧
    |Real.log ((z.field c i).e x) - Real.log ((y.field d i).e x)| ≤ R) ∧
  |exchange b U Q δ z l h c x - exchange b U Q δ y l h d x| ≤
    Trigger.pointGain b U Q δ x * R

theorem local_power {y : Flow D F I} {R : ℝ} (hd : 0 < δ)
    (e : ∀ i, i = l ∨ i = h →
      |(z.field c i).e x - (y.field d i).e x| ≤ R) :
    |exchange b U Q δ z l h c x - exchange b U Q δ y l h d x| ≤
      Trigger.pointGain b U Q δ x * R := by
  let v := ((z.field c l).e x,(z.field c h).e x)
  let u := ((y.field d l).e x,(y.field d h).e x)
  have m : dist v u ≤ R := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_le (e _ (.inl rfl)) (e _ (.inr rfl))
  have p : 0 ≤ Trigger.pointGain b U Q δ x :=
    mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (Trigger.gain_nonneg _)
  have g := Trigger.law_bound b U Q hd x v u
  rw [Real.dist_eq] at g
  exact g.trans (mul_le_mul_of_nonneg_left m p)

variable [Fintype D] [Fintype C] [Fintype I]
  {y : Flow D F I} {R : ℝ}

namespace Check

variable (k : Check g z l h b U Q δ ε ξ) (a : Carrier.Pair g l h b U)
    (s : Solution g) (m : Partition g.geo)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε+ξ)

include k a s m hd he

theorem actual (u : Free g y l h b U Q δ) (hr : radius true δ (ε+ξ) ≤ R)
    (hx : x ∈ Trigger.tube b U Q)
    (hc : x ∈ region (cut z.geo (Trigger.tube b U Q)) c)
    (h₀ : x ∈ region g.geo d) : Local y z l h b U Q δ R d c x := by
  have hz : Trigger.tube b U Q ⊆ g.geo.zone := m.global.symm ▸ subset_univ _
  obtain ⟨fl,fh,_⟩ := determined_pair (consistent m s) a s u (fill m s.cover)
    hd.1 hd.2 h₀ hx.1.1
  obtain ⟨lo,hi⟩ := k.energies a s hz hd he hx hc
  have ec (i) (v : i=l ∨ i=h) : |(z.field c i).e x - (y.field d i).e x| ≤ R := by
    rcases v with rfl|rfl
    · rw [fl]
      exact lo.trans hr
    rw [fh,Ignition.base,show 1+b^2*x 0+(1-Trigger.path b U Q δ x) =
      2+b^2*x 0-Trigger.path b U Q δ x by ring]
    exact hi.trans hr
  refine ⟨fun i hi => ⟨ec i hi,?_⟩,local_power hd.1 ec⟩
  apply le_trans _ (ec i hi)
  have bl : 1 ≤ Ignition.base b x :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hx.1.1)
  rcases hi with rfl|rfl
  · have v := k.nonnegative a s hz hd he hx hc false
    change 0 ≤ (z.field c _).e x - Ignition.base b x at v
    exact Onset.log_gain (bl.trans (sub_nonneg.mp v))
      (bl.trans ((le_add_of_nonneg_right (Trigger.path_nonneg b U Q hd.1.le x)).trans_eq fl.symm))
  have v := k.cap true hc
  simp only [progress,Ignition.Piecewise.offset,↓reduceIte] at v
  apply Onset.log_gain
  · linarith only [bl,v]
  · linarith only [bl,fh,Trigger.path_le b U Q hd.2 x]

theorem applied (u : Free g y l h b U Q δ) (hr : radius true δ (ε+ξ) ≤ R) (c : C) :
    ∀ᵐ x ∂volume.restrict (z.geo.cell c), x ∈ Trigger.tube b U Q → ∀ d, x ∈ g.geo.cell d →
      ∀ i, |z.input c x (index l h i) - y.input d x (index l h i)| ≤
        ξ + Trigger.pointGain b U Q δ x * R := by
  have ty : ∀ᵐ x ∂volume, ∀ d, x ∈ g.geo.cell d → x ∈ region g.geo d :=
    ae_all_iff.mpr fun d => ae_imp_of_ae_restrict (typical g.geo d)
  have pys : ∀ᵐ x ∂volume, ∀ d, x ∈ g.geo.cell d →
      ∀ i, y.input d x (index l h i) =
        g.input d x (index l h i) + oriented i (exchange b U Q δ y l h d x) := by
    apply ae_all_iff.mpr
    intro d
    apply ae_imp_of_ae_restrict
    filter_upwards [u.supplies d] with x hs i
    cases i
    · exact hs.1
    simpa only [index,oriented,↓reduceIte,sub_eq_add_neg] using hs.2
  have tz : ∀ᵐ x ∂volume.restrict (z.geo.cell c), x ∈ Trigger.tube b U Q →
      x ∈ region (cut z.geo (Trigger.tube b U Q)) c := by
    rw [← ae_restrict_iff' (Trigger.tube_closed b U Q).measurableSet,
      Measure.restrict_restrict (Trigger.tube_closed b U Q).measurableSet,inter_comm]
    exact typical (cut z.geo (Trigger.tube b U Q)) c
  filter_upwards [tz,ae_restrict_of_ae ty,ae_restrict_of_ae pys,k.costs c]
    with v tv gy gv cost ht d dx i
  have t₀ := (k.actual a s m hd he u hr ht (tv ht) (gy _ dx)).2
  have E := (le_add_of_nonneg_left (abs_nonneg _)).trans (cost ht d dx i)
  rw [gv _ dx i]
  apply le_trans (abs_sub_le _ (g.input d v (index l h i) +
    oriented i (exchange b U Q δ z l h c v)) _)
  refine add_le_add E ?_
  rw [add_sub_add_left_eq_sub]
  cases i
  · exact t₀
  simpa only [oriented,↓reduceIte,neg_sub_neg,abs_sub_comm] using t₀

end Check

end Kasumi.ComponentControl

namespace Kasumi.ComponentControl
open Set Filter Topology Coupled General MeasureTheory
open Ignition.Piecewise TransportBound TransportScale TransportTransition TransportEnvelope
open TransportPlateau


variable {C E D F I : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {g : Flow D F I} {z : Flow C E I} {l h : I} {b U Q δ ε ξ : ℝ}
  {c : C} {d : D} {x : X}

variable [Fintype D] [Fintype I]

/-- Protect the cold and hot energies against any exact thermal
solution wherever the physical traces of the two models both occur. -/
def Guarantee (keepWall : Bool) (g : Flow D F I) (l h : I) (b U Q δ ε ξ R : ℝ) :=
  ∀ y, Free g y l h b U Q δ → ∀ z : Flow D F I, Check g z l h b U Q δ ε ξ →
    (keepWall = true → FixedWall z l h b U Q) →
    (∀ c d x, x ∈ Trigger.tube b U Q → x ∈ region (cut z.geo (Trigger.tube b U Q)) c →
      x ∈ region g.geo d → Local y z l h b U Q δ R d c x) ∧
    ∀ c, ∀ᵐ x ∂volume.restrict (z.geo.cell c), x ∈ Trigger.tube b U Q → ∀ d, x ∈ g.geo.cell d →
      ∀ i, |z.input c x (index l h i) - y.input d x (index l h i)| ≤
        ξ + Trigger.pointGain b U Q δ x * R

variable [DecidableEq I] {R : ℝ}

theorem guarantee_iff (keepWall : Bool) (a : Carrier.Pair g l h b U) (s : Solution g)
    (m : Partition g.geo) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) (hj : 0 ≤ ξ) :
    Guarantee keepWall g l h b U Q δ ε ξ R ↔ radius true δ (ε+ξ) ≤ R := by
  have hz : Trigger.tube b U Q ⊆ g.geo.zone := m.global.symm ▸ subset_univ _
  have e := add_nonneg he hj
  refine ⟨fun f => ?_,fun hr _ u _ k _ =>
    ⟨fun _ _ _ hx hc h₀ => k.actual a s m hd e u hr hx hc h₀,k.applied a s m hd e u hr⟩⟩
  apply (sharp_iff keepWall a s m.cells hz hd he hj).mp
  intro w v p c x hx hc i
  have full := fill m s.cover
  obtain ⟨d,dx⟩ := full x
  have u := Ignition.Piecewise.actual a
    (Ignition.fit a s (Ignition.active b U Q hd.1.le hd.2))
  obtain ⟨fl,fh,_⟩ := determined_pair (consistent m s) a s u full hd.1 hd.2 dx hx.1.1
  have k := (f _ u w v p).1 c d x hx hc dx
  cases i
  · have q := (k.1 l (.inl rfl)).1
    rwa [fl,← sub_sub] at q
  have q := (k.1 h (.inr rfl)).1
  rw [fh,abs_sub_comm] at q
  simp only [progress,↓reduceIte,Ignition.Piecewise.offset]
  rw [show 1-((w.field c h).e x-Ignition.base b x)-Trigger.path b U Q δ x =
    Ignition.base b x+(1-Trigger.path b U Q δ x)-(w.field c h).e x by ring]
  exact q

theorem least_guarantee (keepWall : Bool) (a : Carrier.Pair g l h b U) (s : Solution g)
    (m : Partition g.geo) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) (hj : 0 ≤ ξ) :
    IsLeast {R | Guarantee keepWall g l h b U Q δ ε ξ R} (radius true δ (ε+ξ)) :=
  ⟨(guarantee_iff keepWall a s m hd he hj).mpr le_rfl,
    fun _ => (guarantee_iff keepWall a s m hd he hj).mp⟩

theorem smaller_fails (keepWall : Bool) (a : Carrier.Pair g l h b U) (s : Solution g)
    (m : Partition g.geo) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) (hj : 0 ≤ ξ)
    (hr : R < radius true δ (ε+ξ)) :
    ∃ z : Flow D F I, Check g z l h b U Q δ ε ξ ∧ (keepWall = true → FixedWall z l h b U Q) ∧
      ∃ c x, x ∈ Trigger.tube b U Q ∧ x ∈ region (cut z.geo (Trigger.tube b U Q)) c ∧
        ∃ i, R < |progress b z l h c i x - Trigger.path b U Q δ x| := by
  have hz : Trigger.tube b U Q ⊆ g.geo.zone := m.global.symm ▸ subset_univ _
  have f := mt (sharp_iff keepWall a s m.cells hz hd he hj (R:=R)).mp (not_le.mpr hr)
  unfold protects at f
  push_neg at f
  exact f

end Kasumi.ComponentControl

namespace Kasumi.ComponentControl
open Set Filter Topology Coupled General MeasureTheory
open Ignition.Piecewise TransportBound TransportScale TransportTransition TransportEnvelope
open TransportPlateau


variable {C E D F I : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {g : Flow D F I} {z : Flow C E I} {l h : I} {b U Q δ ε ξ : ℝ}
  {c : C} {d : D} {x : X}

variable [Fintype D] [Fintype I] [DecidableEq I]

open TransportGrid in
theorem compute_guarantee (keepWall : Bool) (a : Carrier.Pair g l h b U) (s : Solution g)
    (m : Partition g.geo) {d e j τ : ℚ} (he : 0 ≤ e) (hj : 0 ≤ j)
    {o : Result} (ho : compute true d (e+j) τ = some o) :
    Guarantee keepWall g l h b U Q d e j o.bounds.hi ∧
    (∀ R < (o.bounds.lo:ℝ), ¬Guarantee keepWall g l h b U Q d e j R) ∧
    width o.bounds < τ ∧
    |(middle o.bounds:ℝ) - radius true d ((e:ℝ)+j)| < (τ:ℝ)/2 := by
  obtain ⟨k,v,w,_⟩ := compute_correct ho
  have hd := valid_regular k
  rw [Rat.cast_add] at v
  have r {R : ℝ} := guarantee_iff (Q:=Q) (R:=R) keepWall a s m hd
    (Rat.cast_nonneg.mpr he) (Rat.cast_nonneg.mpr hj)
  exact ⟨r.mpr v.2,fun _ hc h => not_le.mpr (hc.trans_le v.1) (r.mp h),w,
    (midpoint v).trans_lt (div_lt_div_of_pos_right (Rat.cast_lt.mpr w) zero_lt_two)⟩

open General.Axial

/-- The background solution, the exact thermal problem, and a
machine-evaluable bracket with a matching impossibility statement. -/
theorem computed_shock (q : Shock.Strength) (M Y Z : ℝ) {b a : ℝ}
    (hb : 0 ≤ b) (ha : 0 ≤ a)
    {d e j τ : ℚ} (h : TransportGrid.Valid d (e+j) τ) (he : 0 ≤ e) (hj : 0 ≤ j) :
    let g := Onset.background q M Y Z b a
    (∃ z, Onset.Closed q M Y Z b a d z ∧
       ∀ y, Onset.Closed q M Y Z b a d y → Onset.SameFuture z y) ∧
    ∃ o, TransportGrid.compute true d (e+j) τ = some o ∧ TransportGrid.width o.bounds < τ ∧
      ∀ keepWall : Bool,
        Guarantee keepWall g Onset.liquid Onset.solid b M q.Q d e j o.bounds.hi ∧
        ∀ R < (o.bounds.lo:ℝ), ¬Guarantee keepWall g Onset.liquid Onset.solid b M q.Q d e j R := by
  obtain ⟨o,ho⟩ := TransportGrid.compute_valid true h
  have c := fun keepWall => compute_guarantee (Q:=q.Q) keepWall (Onset.pair q M Y Z b a)
    (Onset.solution q M Y Z hb ha) (Onset.partition q M Y Z b a) he hj ho
  exact ⟨Onset.complete q M Y Z hb ha (TransportGrid.valid_regular h),o,ho,(c true).2.2.1,
    fun f => ⟨(c f).1,(c f).2.1⟩⟩

end Kasumi.ComponentControl

end

#print axioms Kasumi.ComponentControl.Check.nonnegative
#print axioms Kasumi.ComponentControl.Check.ordered
#print axioms Kasumi.ComponentControl.Check.saturated
#print axioms Kasumi.ComponentControl.Check.strict_wall
#print axioms Kasumi.ComponentControl.ramp_smooth
#print axioms Kasumi.ComponentControl.ramp_rate
#print axioms Kasumi.ComponentControl.ramp_defect
#print axioms Kasumi.ComponentControl.attain_wall
#print axioms Kasumi.ComponentControl.attainable_iff
#print axioms Kasumi.ComponentControl.local_power
#print axioms Kasumi.ComponentControl.Check.actual
#print axioms Kasumi.ComponentControl.Check.applied
#print axioms Kasumi.ComponentControl.guarantee_iff
#print axioms Kasumi.ComponentControl.least_guarantee
#print axioms Kasumi.ComponentControl.smaller_fails
#print axioms Kasumi.ComponentControl.compute_guarantee
#print axioms Kasumi.ComponentControl.computed_shock
