import transport_shadow
import transport_pair

/-! Two-sided recovery on arbitrary numerical partitions. One common solution and simultaneous sharp radii. -/
noncomputable section

namespace Kasumi.ThermalShadow
open Set Filter Topology Coupled General MeasureTheory
open ComponentControl Ignition.Piecewise TransportBound TransportScale TransportLimit
open TransportTransition TransportPlateau

variable {C E D F I : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {g : Flow D F I} {z : Flow C E I} {l h : I} {b U Q δ ε ξ : ℝ}
  {c : C} {d : D} {x : X}

variable [Fintype C] [Fintype D] [Fintype I] {m η τ R : ℝ} {w : Scalar}

def Initial (z : Flow C E I) (l h : I) (b U Q η : ℝ) :=
  ∀ c i x, x ∈ Trigger.tube b U Q → x ∈ region (cut z.geo (Trigger.tube b U Q)) c →
    x 0 = 0 → |progress b z l h c i x| ≤ η

def Fits (z : Flow C E I) (l h : I) (b U Q : ℝ) (w : Scalar) (R : ℝ) :=
  ∀ c i x, x ∈ Trigger.tube b U Q → x ∈ region (cut z.geo (Trigger.tube b U Q)) c →
    |progress b z l h c i x - w x| ≤ R

namespace Fits

omit [Fintype C] [Fintype I] in
theorem energies (h₀ : Fits z l h b U Q w R)
    (hx : x ∈ Trigger.tube b U Q) (hc : x ∈ region (cut z.geo (Trigger.tube b U Q)) c) :
    |(z.field c l).e x - (1+b^2*x 0+w x)| ≤ R ∧
    |(z.field c h).e x - (2+b^2*x 0-w x)| ≤ R := by
  have lo := h₀ c false x hx hc
  have hi := h₀ c true x hx hc
  simp only [progress,Bool.false_eq_true,↓reduceIte,Ignition.Piecewise.offset,Ignition.base] at lo hi
  constructor
  · rw [← sub_sub]
    exact lo
  rw [abs_sub_comm,show 2+b^2*x 0-w x-(z.field c h).e x =
    1-((z.field c h).e x-(1+b^2*x 0))-w x by ring]
  exact hi

end Fits

variable (k : Inputs g z l h b U Q 0 ε ξ)
include k

theorem signed_traces (a : Carrier.Pair g l h b U) (s : Solution g)
    (hz : Trigger.tube b U Q ⊆ g.geo.zone)
    (hi : 0 ≤ η) (he : 0 ≤ ε+ξ) (initial : Initial z l h b U Q η)
    (hx : x ∈ Trigger.tube b U Q) :
    PairTrace (fun c => arc b U x ⁻¹' region (cut z.geo (Trigger.tube b U Q)) c)
      (fun c i => progress b z l h c i ∘ arc b U x) (level b U Q x) η (ε+ξ) where
  level := level_range _ _ _ _
  initial := hi
  error := he
  closed _ := (region_closed _ _).preimage (arc_cont _ _ _)
  cover _ ht := cut_fill k.sites k.zone k.cover (inside hx ht)
  same c d i _ ht u v := k.common c d i _ (inside hx ht) u v
  start c i hc := initial c i _
    (inside hx (left_mem_Icc.mpr zero_le_one)) hc (arc_time _ _ _ _)
  step c i t _ hc := by
    refine ⟨_,arc_value b U (k.smooth c i) x t,?_⟩
    have hh := k.defect_bound a s hz (x:=arc b U x t) i (c:=c) hc
    rw [arc_exchange] at hh
    suffices e : TransportEnvelope.source 0 (level b U Q x) t (mix b z l h c (arc b U x t)) =
        forcing (level b U Q x) t (mean (fun i => progress b z l h c i ∘ arc b U x) t) from
      e ▸ hh
    simp only [TransportEnvelope.source,flow,forcing,rate,mix,mean,Function.comp_apply]
    ring

end Kasumi.ThermalShadow

namespace Kasumi.ThermalShadow
open Set Filter Topology Coupled General MeasureTheory
open ComponentControl Ignition.Piecewise TransportBound TransportScale TransportLimit
open TransportTransition TransportPlateau

/-- Glue measurements on a finite closed cover with matching values.
No derivative matching is needed. -/
theorem glue_on {C Y : Type*} [Finite C] [TopologicalSpace Y] {S : Set Y}
    (A : C → Set Y) (ha : ∀ c, IsClosed (A c)) (h : ∀ x ∈ S, ∃ c, x ∈ A c)
    (u : C → Y → ℝ) (hu : ∀ c, Continuous (u c))
    (he : ∀ c d x, x ∈ S → x ∈ A c → x ∈ A d → u c x = u d x) :
    ∃ f : Y → ℝ, ContinuousOn f S ∧ ∀ c x, x ∈ S → x ∈ A c → f x = u c x := by
  classical
  let f := fun x => if hx : x ∈ S then u (h x hx).choose x else 0
  have key (c x) (hx : x ∈ S) (hc : x ∈ A c) : f x = u c x := by
    rw [show f x = _ from dif_pos hx]
    exact he _ _ x hx (h x hx).choose_spec hc
  refine ⟨f,?_,key⟩
  rw [continuousOn_iff_continuous_restrict,continuous_iff_isClosed]
  intro B hB
  have e : S.restrict f ⁻¹' B = ⋃ c, (Subtype.val : S → Y) ⁻¹' (A c ∩ (u c ⁻¹' B)) := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,restrict_apply]
    obtain ⟨c,hc⟩ := h x x.property
    refine ⟨fun j => ⟨c,hc,?_⟩,fun ⟨d,hd,j⟩ => ?_⟩
    · rwa [← key c x x.property hc]
    rwa [key d x x.property hd]
  rw [e]
  exact isClosed_iUnion_of_finite fun c =>
    ((ha c).inter (hB.preimage (hu c))).preimage continuous_subtype_val


variable {C E D F I : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {g : Flow D F I} {z : Flow C E I} {l h : I} {b U Q δ ε ξ : ℝ}
  {c : C} {d : D} {x : X}

variable [Fintype C] [Fintype D] [Fintype I] {m η τ R : ℝ} {w : Scalar}

def labels (b U Q : ℝ) := endpoint b U Q 1 ⁻¹' Trigger.tube b U Q

theorem labels_closed (b U Q : ℝ) : IsClosed (labels b U Q) :=
  (Trigger.tube_closed _ _ _).preimage (endpoint_c1 _ _ _ _).continuous

theorem label_mem (hx : x ∈ Trigger.tube b U Q) : Trigger.label b U Q x ∈ labels b U Q := by
  rw [labels,mem_preimage,endpoint_eq]
  exact inside hx end_time

variable (k : Inputs g z l h b U Q 0 ε ξ)
include k

omit [Fintype D] in
theorem terminal_measurement :
    ∃ f : Vec → ℝ, ContinuousOn f (labels b U Q) ∧
    ∀ c y, y ∈ labels b U Q → endpoint b U Q 1 y ∈ region (cut z.geo (Trigger.tube b U Q)) c →
      f y = mix b z l h c (endpoint b U Q 1 y) := by
  have he := (endpoint_c1 b U Q 1).continuous
  refine glue_on (fun c => endpoint b U Q 1 ⁻¹' region (cut z.geo (Trigger.tube b U Q)) c)
    (fun c => (region_closed _ _).preimage he)
    (fun _ hx => cut_fill k.sites k.zone k.cover hx)
    (fun c => mix b z l h c ∘ endpoint b U Q 1)
    (fun c => (((k.smooth c false).continuous.add
      (k.smooth c true).continuous).div_const (2:ℝ)).comp he) ?_
  intro c d y hy hc hd
  simp only [Function.comp_apply,mix,k.common c d _ (endpoint b U Q 1 y) hy hc hd]

end Kasumi.ThermalShadow

namespace Kasumi.ThermalShadow
open Set Filter Topology Coupled General MeasureTheory
open ComponentControl Ignition.Piecewise TransportBound TransportScale TransportLimit
open TransportTransition TransportPlateau
variable {C : Type*} {A : C → Set ℝ} {f : C → Bool → ℝ → ℝ} {α η ε m s t τ : ℝ}
  {c d : C}

/-- Smoothing may move the delay to the left. For small times the
entire physical square root lies within budget. At all later times
part of the backward defect allowance has already been spent. -/
theorem root_room (hm : m ∈ Ioc (0:ℝ) (1/16)) (he : ε ≤ m)
    (ha : α ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (h : Real.sqrt m < charge α s) :
    Real.sqrt (ε*(1-s)) + 2*m ≤ Real.sqrt m := by
  have r := Real.sqrt_nonneg m
  have g := Real.sq_sqrt hm.1.le
  have a : Real.sqrt m ≤ 1/4 := Real.sqrt_le_iff.mpr ⟨by norm_num,hm.2.trans_eq (by norm_num)⟩
  have d : 2*m ≤ Real.sqrt m := by nlinarith only [r,g,a]
  have f : amplitude s ≤ s/4 := by
    unfold amplitude
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hs.1,hs.2,mul_nonneg hs.1 (sq_nonneg s)]
  have k : Real.sqrt m ≤ s/4 :=
    h.le.trans ((mul_le_of_le_one_left (amplitude_nonneg _) ha.2).trans f)
  apply le_sub_iff_add_le.mp
  apply Real.sqrt_le_iff.mpr
  refine ⟨sub_nonneg.mpr d,(mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hs.2)).trans ?_⟩
  linarith only [g,mul_le_mul_of_nonneg_left k hm.1.le,sq_nonneg m]

theorem root_subadd (u v : ℝ) (hv : 0 ≤ v) :
    Real.sqrt (max (u+v) 0) ≤ Real.sqrt u + Real.sqrt v := by
  have a := Real.sqrt_nonneg u
  have b := Real.sqrt_nonneg v
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg a b,max_le ?_ (sq_nonneg _)⟩
  have g : u ≤ (Real.sqrt u)^2 := by
    rcases le_total 0 u with h|h
    · exact (Real.sq_sqrt h).ge
    exact h.trans (sq_nonneg _)
  linarith only [g,Real.sq_sqrt hv,mul_nonneg a b]

namespace PairTrace

variable (p : PairTrace A f α η ε)
include p
variable [Finite C]

theorem power (hm : m ∈ Ioc (0:ℝ) (1/16)) (hb : η+ε ≤ m)
    (hs : s ∈ Icc 0 1) (hc : s ∈ A c) (hd : 1 ∈ A d)
    {w : ℝ} (h₀ : 0 ≤ w) (hl : w ≤ delay (charge α 1) (mean (f d) 1))
    (hu : delay (charge α 1) (mean (f d) 1) ≤ w+2*m) :
    |Trigger.shape 0 (mean (f c) s) - Trigger.shape 0 (Evolve.start (charge α s-w))| ≤
      Real.sqrt m := by
  let v := max (charge α s-w) 0
  have hn : 0 ≤ v := le_max_right _ _
  have hq := charge_range p.level hs
  have hv : v ≤ charge α s := max_le (sub_le_self _ h₀) hq.1
  have lo : Evolve.start (charge α s-w) ≤ 1/4 :=
    (pow_le_pow_left₀ hn (hv.trans hq.2) 2).trans (by norm_num)
  rw [active (p.active_band (hb.trans hm.2) hs hc),active lo,Evolve.start,Real.sqrt_sq hn]
  have he : ε ≤ m := (le_add_of_nonneg_left p.initial).trans hb
  have hk := mul_nonneg p.error (sub_nonneg.mpr hs.2)
  apply abs_sub_le_iff.mpr
  constructor
  · apply sub_le_iff_le_add.mpr
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg (Real.sqrt_nonneg _) hn,?_⟩
    rcases le_total (Real.sqrt (mean (f d) 1)) (charge α 1) with b|b
    · have u := p.reverse_high (hb.trans hm.2) hs hc hd b
      have z := start_mono (sub_le_sub_left hl (charge α s))
      have j := (mul_le_of_le_one_right p.error (sub_le_self (1:ℝ) hs.1)).trans he
      change _ ≤ v^2 at z
      change _ ≤ (Real.sqrt m+v)^2
      linarith only [u,z,j,Real.sq_sqrt hm.1.le,mul_nonneg (Real.sqrt_nonneg m) hn]
    rw [delay,max_eq_right (sub_nonpos.mpr b)] at hl
    unfold v
    rw [hl.antisymm h₀,sub_zero,max_eq_left hq.1,add_comm]
    have k := (add_le_add (le_refl η) (mul_le_of_le_one_right p.error hs.2)).trans hb
    unfold mean
    linarith only [p.peak false hs hc hm.1 k,p.peak true hs hc hm.1 k]
  change v - Real.sqrt (mean (f c) s) ≤ _
  rcases le_or_gt (charge α s) (Real.sqrt m) with g|g
  · exact (sub_le_self _ (Real.sqrt_nonneg _)).trans (hv.trans g)
  have h := Real.sqrt_le_sqrt (p.reverse_low hs hc hd)
  rw [Evolve.start,Real.sqrt_sq (le_max_right _ _)] at h
  have a := h.trans (root_subadd _ _ hk)
  apply sub_le_iff_le_add.mpr
  refine max_le ?_ (by positivity)
  linarith only [le_max_left (charge α s - delay (charge α 1) (mean (f d) 1)) 0,a,
    root_room hm he p.level hs g,hu]

end PairTrace

end Kasumi.ThermalShadow

namespace Kasumi.ThermalShadow
open Set Filter Topology Coupled General MeasureTheory
open ComponentControl Ignition.Piecewise TransportBound TransportScale TransportLimit
open TransportTransition TransportPlateau

variable {C E D F I : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {g : Flow D F I} {z : Flow C E I} {l h : I} {b U Q δ ε ξ : ℝ}
  {c : C} {d : D} {x : X}

variable [Fintype C] [Fintype D] [Fintype I] {m η τ R : ℝ} {w : Scalar}

open scoped ContDiff

def closing (z : Flow C E I) (l h : I) (b U Q : ℝ) (d : C) (x : X) :=
  delay (charge (level b U Q x) 1) (mix b z l h d (arc b U x 1))

def Selects (z : Flow C E I) (l h : I) (b U Q : ℝ) (θ : Vec → ℝ) (e : ℝ) :=
  ∀ x ∈ Trigger.tube b U Q, ∀ d, arc b U x 1 ∈ region (cut z.geo (Trigger.tube b U Q)) d →
    θ (Trigger.label b U Q x) ≤ closing z l h b U Q d x ∧
    closing z l h b U Q d x ≤ θ (Trigger.label b U Q x)+e

theorem end_charge (b U Q : ℝ) (x : X) :
    Trigger.amp b U Q (arc b U x 1) = charge (level b U Q x) 1 := by
  rw [amp_level,arc_time,level,arc,Trigger.beta_along]
  rfl

def Charged (z : Flow C E I) (l h : I) (b U Q : ℝ) (w : Scalar) (m : ℝ) :=
  ∀ c x, x ∈ Trigger.tube b U Q → x ∈ region (cut z.geo (Trigger.tube b U Q)) c →
    |exchange b U Q 0 z l h c x - input b U Q 0 w x| ≤
      2*Trigger.speed b U Q x * Real.sqrt m

variable (k : Inputs g z l h b U Q 0 ε ξ)
include k

omit [Fintype D] in
theorem select_one {e : ℝ} (he : 0 < e) :
    ∃ θ : Vec → ℝ, ContDiff ℝ 1 θ ∧ (∀ y, 0 ≤ θ y) ∧ Selects z l h b U Q θ e := by
  obtain ⟨f,hf,hm⟩ := terminal_measurement k
  let u y := delay (Trigger.amp b U Q (endpoint b U Q 1 y)) (f y)
  have hc : ContinuousOn u (labels b U Q) :=
    (((Trigger.amp_c1 _ _ _).continuous.comp (endpoint_c1 _ _ _ _).continuous).continuousOn.sub
      hf.sqrt).sup continuousOn_const
  obtain ⟨θ,hθ,hp,hu⟩ := TransportSelector.selectOn (labels_closed b U Q) hc
    (fun _ _ => le_max_right _ _) continuousOn_const (fun _ _ => he)
  refine ⟨θ,by simpa using contDiff_infty.mp hθ 1,hp,?_⟩
  intro x hx d hd
  have h₀ := label_mem hx
  have m := hm d _ h₀ (by rwa [endpoint_eq])
  have ht : u (Trigger.label b U Q x) = closing z l h b U Q d x := by
    unfold u
    rw [m,endpoint_eq,end_charge]
    rfl
  rw [← ht]
  exact ⟨(hu _ h₀).1,(hu _ h₀).2.le⟩

variable (a : Carrier.Pair g l h b U) (s : Solution g)
  (hz : Trigger.tube b U Q ⊆ g.geo.zone)
include a s hz

theorem supply (hi : 0 ≤ η) (he : 0 ≤ ε+ξ) (initial : Initial z l h b U Q η)
    (hm : m ∈ Ioc (0:ℝ) (1/16)) (hb : η+(ε+ξ) ≤ m)
    {θ : Vec → ℝ} (hn : ∀ y, 0 ≤ θ y) (hs : Selects z l h b U Q θ (2*m)) :
    Charged z l h b U Q (Ignition.wait b U Q θ) m := by
  intro c x hx hc
  obtain ⟨d,hd⟩ := cut_fill k.sites k.zone k.cover (inside hx end_time)
  have t := hs x hx d hd
  have m₀ : arc b U x (x 0) ∈ region (cut z.geo (Trigger.tube b U Q)) c := by rwa [arc_here]
  have v := (signed_traces k a s hz hi he initial hx).power hm hb hx.1 (c:=c) (d:=d)
    m₀ hd (hn _) t.1 t.2
  have j := mul_nonneg zero_le_two (Trigger.speed_nonneg b U Q hx.1.1)
  rw [exchange_mix,input_eq,← mul_sub,abs_mul,abs_of_nonneg j]
  apply mul_le_mul_of_nonneg_left _ j
  simpa only [Function.comp_apply,arc_here,Ignition.wait,charge,amp_level,mix,mean] using v

theorem recover (hi : 0 ≤ η) (he : 0 ≤ ε+ξ) (initial : Initial z l h b U Q η)
    (hm : m ∈ Ioc (0:ℝ) (1/16)) (hb : η+(ε+ξ) ≤ m) :
    ∃ w, Ignition.History b U Q 0 w ∧ Fits z l h b U Q w (tubeRadius m) ∧
      Charged z l h b U Q w m := by
  obtain ⟨θ,hθ,hn,hs⟩ := select_one k (mul_pos zero_lt_two hm.1)
  refine ⟨_,Ignition.waiting b U Q hθ hn,?_,supply k a s hz hi he initial hm hb hn hs⟩
  intro c i x hx hc
  obtain ⟨d,hd⟩ := cut_fill k.sites k.zone k.cover (inside hx end_time)
  have t := hs x hx d hd
  have m₀ : arc b U x (x 0) ∈ region (cut z.geo (Trigger.tube b U Q)) c := by rwa [arc_here]
  have em : 2*m ≤ Real.sqrt m := by
    have g : Real.sqrt m ≤ 1/4 := Real.sqrt_le_iff.mpr ⟨by norm_num,hm.2.trans_eq (by norm_num)⟩
    nlinarith only [Real.sqrt_nonneg m,g,Real.sq_sqrt hm.1.le]
  have v := (signed_traces k a s hz hi he initial hx).combined hm hb hx.1 (c:=c) (d:=d)
    m₀ hd (hn _) t.1 (t.2.trans (add_le_add le_rfl em)) i
  simpa only [Function.comp_apply,arc_here,Ignition.wait,charge,amp_level] using v

theorem fresh (initial : Initial z l h b U Q 0)
    (ht : τ ∈ Ioc (0:ℝ) (1/4)) (hr : ε+ξ = τ^3) :
    ∃ w, Ignition.History b U Q 0 w ∧ Fits z l h b U Q w (3*τ^2/4) ∧
      Charged z l h b U Q w (ε+ξ) := by
  have hm : ε+ξ ∈ Ioc (0:ℝ) (1/16) := by
    rw [hr]
    exact ⟨pow_pos ht.1 3,TransportOnset.small_cube ht⟩
  have em : 2*(ε+ξ) ≤ τ^2 := by
    rw [hr]
    linarith only [mul_le_mul_of_nonneg_right ht.2 (sq_nonneg τ),sq_nonneg τ]
  obtain ⟨θ,hθ,hn,hs⟩ := select_one k (mul_pos zero_lt_two hm.1)
  refine ⟨_,Ignition.waiting b U Q hθ hn,?_,
    supply k a s hz le_rfl hm.1.le initial hm (zero_add _).le hn hs⟩
  intro c i x hx hc
  obtain ⟨d,hd⟩ := cut_fill k.sites k.zone k.cover (inside hx end_time)
  have t := hs x hx d hd
  have m₀ : arc b U x (x 0) ∈ region (cut z.geo (Trigger.tube b U Q)) c := by rwa [arc_here]
  have p := signed_traces k a s hz le_rfl (hr.symm ▸ (pow_pos ht.1 3).le) initial hx
  rw [hr] at p
  have v := p.precise ht hx.1 (c:=c) (d:=d) m₀ hd (hn _) t.1 (t.2.trans (add_le_add le_rfl em)) i
  simpa only [Function.comp_apply,arc_here,Ignition.wait,charge,amp_level] using v

theorem exact_start (initial : Initial z l h b U Q 0)
    (hr : ε+ξ ∈ Ioc (0:ℝ) (1/64)) :
    ∃ w, Ignition.History b U Q 0 w ∧ Fits z l h b U Q w (3/4*(ε+ξ)^(2/3:ℝ)) ∧
      Charged z l h b U Q w (ε+ξ) := by
  obtain ⟨τ,ht,e,q⟩ := TransportOnset.cube_root hr
  rw [← q,show 3/4*τ^2=3*τ^2/4 by ring]
  exact fresh k a s hz initial ht e.symm

end Kasumi.ThermalShadow

namespace Kasumi.ThermalShadow
open Set Filter Topology Coupled General MeasureTheory
open ComponentControl Ignition.Piecewise TransportBound TransportScale TransportLimit
open TransportTransition TransportPlateau

variable {C E D F I : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {g : Flow D F I} {z : Flow C E I} {l h : I} {b U Q δ ε ξ : ℝ}
  {c : C} {d : D} {x : X}

variable [Fintype C] [Fintype D] [Fintype I] {m η τ R : ℝ} {w : Scalar}

variable {y : Flow D F I} {B : ℝ}

def powerRadius (m : ℝ) := 3 * Real.sqrt 3 / 16 * Real.sqrt m

theorem short (hm : m ∈ Ioc (0:ℝ) (1/16)) : tubeRadius m ≤ 1/8 := by
  have a : Real.sqrt m ≤ 1/4 := Real.sqrt_le_iff.mpr ⟨by norm_num,hm.2.trans_eq (by norm_num)⟩
  unfold tubeRadius
  linarith only [a,hm.2]

theorem factor (b U Q m : ℝ) (x : X) :
    2 * Trigger.speed b U Q x * Real.sqrt m ≤ powerRadius m := by
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  linarith only [(le_abs_self _).trans (Trigger.speed_sharp b U Q x)]

theorem caloric {u v : ℝ} (hv : 1 ≤ v) (hr : R ≤ 1/8) (h : |u-v| ≤ R) :
    7/8 ≤ u ∧ |Real.log u - Real.log v| ≤ 8/7*R := by
  have a : 7/8 ≤ u := by linarith only [hv,(abs_le.mp h).1,hr]
  refine ⟨a,?_⟩
  have e := Onset.log_gain (u:=8/7*u) (v:=8/7*v) (by linarith only [a]) (by linarith only [hv])
  rw [Real.log_mul (by norm_num) (by linarith only [a]),
    Real.log_mul (by norm_num) (by linarith only [hv]),add_sub_add_left_eq_sub,
    ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8/7)] at e
  exact e.trans (mul_le_mul_of_nonneg_left h (by norm_num))

/-- One true flow for both physical energies, their logarithms, the
exchange evaluated on the two states and both applied supplies. -/
def Together (y : Flow D F I) (z : Flow C E I) (l h : I) (b U Q ξ R B : ℝ) :=
  (∀ c d x, x ∈ Trigger.tube b U Q → x ∈ region (cut z.geo (Trigger.tube b U Q)) c →
    x ∈ region y.geo d →
    (∀ i, i=l ∨ i=h → |(z.field c i).e x - (y.field d i).e x| ≤ R ∧
      7/8 ≤ (z.field c i).e x ∧ |Real.log ((z.field c i).e x)-Real.log ((y.field d i).e x)| ≤ 8/7*R) ∧
    |exchange b U Q 0 z l h c x - exchange b U Q 0 y l h d x| ≤ B) ∧
  ∀ c, ∀ᵐ x ∂volume.restrict (z.geo.cell c), x ∈ Trigger.tube b U Q → ∀ d, x ∈ y.geo.cell d →
    ∀ i, |z.input c x (index l h i) - y.input d x (index l h i)| ≤ ξ + B

omit [Fintype C] [Fintype D] [Fintype I] in
theorem enlarge (a : Together y z l h b U Q ξ R B) {R' B' : ℝ} (hr : R ≤ R') (hb : B ≤ B') :
    Together y z l h b U Q ξ R' B' := by
  refine ⟨?_,?_⟩
  · intro c d x hx hc hd
    obtain ⟨e,p⟩ := a.1 c d x hx hc hd
    exact ⟨fun i hi => ⟨(e i hi).1.trans hr,(e i hi).2.1,
      (e i hi).2.2.trans (mul_le_mul_of_nonneg_left hr (by norm_num))⟩,p.trans hb⟩
  intro c
  filter_upwards [a.2 c] with x hx h₀ d hd i using (hx h₀ d hd i).trans (add_le_add le_rfl hb)

variable [DecidableEq I]

omit [Fintype D] [Fintype I] in
theorem prescribed (a : Carrier.Pair g l h b U) (Q : ℝ) (w : Scalar) (d : D) (x : X) :
    exchange b U Q 0 (Ignition.trial g l h b U Q 0 w) l h d x = input b U Q 0 w x := by
  rw [exchange,Ignition.trial,(Carrier.cold a _ _ d x).1,(Carrier.hot a _ _ d x).1]
  rfl

omit [Fintype D] [Fintype I] in
theorem supply_at (a : Carrier.Pair g l h b U) (Q : ℝ) (w : Scalar) (d : D) (x : X) (i : Bool) :
    (Ignition.trial g l h b U Q 0 w).input d x (index l h i) =
      g.input d x (index l h i) + oriented i (input b U Q 0 w x) := by
  cases i
  · exact (Carrier.cold a _ _ d x).2.1
  rw [index,oriented,Ignition.trial,if_pos rfl,if_pos rfl,(Carrier.hot a _ _ d x).2.1,sub_eq_add_neg]
  rfl

omit [Fintype D] [Fintype C] in
theorem compare (k : Inputs g z l h b U Q 0 ε ξ) (a : Carrier.Pair g l h b U)
    (hw : Ignition.History b U Q 0 w) (hr : R ≤ 1/8) (u : Fits z l h b U Q w R)
    (p : Charged z l h b U Q w m) :
    Together (Ignition.trial g l h b U Q 0 w) z l h b U Q ξ R (powerRadius m) := by
  refine ⟨?_,?_⟩
  · intro c d x hx hc _
    obtain ⟨j,v⟩ := u.energies hx hc
    obtain ⟨hn,hh⟩ := Ignition.dominant hw le_rfl hx.1.1
    have hb := mul_nonneg (sq_nonneg b) hx.1.1
    constructor
    · intro i hi
      rcases hi with rfl|rfl
      · rw [Ignition.trial,(Carrier.cold a _ _ d x).1]
        exact ⟨j,caloric (by linarith only [hn,hb]) hr j⟩
      rw [Ignition.trial,(Carrier.hot a _ _ d x).1,
        show 1+b^2*x 0+(1-w x) = 2+b^2*x 0-w x by ring]
      exact ⟨v,caloric (by linarith only [hb,hh,Trigger.path_le b U Q (by norm_num : (0:ℝ) ≤ 1/4) x]) hr v⟩
    rw [prescribed a]
    exact (p c x hx hc).trans (factor _ _ _ _ _)
  intro c
  have tz : ∀ᵐ x ∂volume.restrict (z.geo.cell c), x ∈ Trigger.tube b U Q →
      x ∈ region (cut z.geo (Trigger.tube b U Q)) c := by
    rw [← ae_restrict_iff' (Trigger.tube_closed b U Q).measurableSet,
      Measure.restrict_restrict (Trigger.tube_closed b U Q).measurableSet,inter_comm]
    exact typical (cut z.geo (Trigger.tube b U Q)) c
  filter_upwards [tz,k.costs c] with v tv cost ht d dx i
  have e := (le_add_of_nonneg_left (abs_nonneg _)).trans (cost ht d dx i)
  have t := (p c v ht (tv ht)).trans (factor _ _ _ _ _)
  rw [supply_at a]
  apply le_trans (abs_sub_le _ (g.input d v (index l h i) +
    oriented i (exchange b U Q 0 z l h c v)) _)
  refine add_le_add e ?_
  rw [add_sub_add_left_eq_sub]
  cases i
  · exact t
  simpa only [oriented,↓reduceIte,neg_sub_neg,abs_sub_comm] using t

end Kasumi.ThermalShadow

namespace Kasumi.ThermalShadow
open Set Filter Topology Coupled General MeasureTheory
open ComponentControl Ignition.Piecewise TransportBound TransportScale TransportLimit
open TransportTransition TransportPlateau

variable {C E D F I : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {g : Flow D F I} {z : Flow C E I} {l h : I} {b U Q δ ε ξ : ℝ}
  {c : C} {d : D} {x : X}

variable [Fintype C] [Fintype D] [Fintype I] {m η τ R : ℝ} {w : Scalar}

variable {y : Flow D F I} {B : ℝ}

theorem peak_in (b U Q : ℝ) : Trigger.peak U Q ∈ Trigger.tube b U Q := by
  refine ⟨⟨?_,?_⟩,fun i => ?_⟩
  · change 0 ≤ Real.sqrt 3 / 3
    positivity
  · change Real.sqrt 3 / 3 ≤ 1
    rw [div_le_iff₀ (by norm_num)]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  rw [Trigger.peak_label]
  simp

theorem pulse_peak (b U Q : ℝ) (hm : m ≤ 1/16) :
    input b U Q 0 (pulse b U Q m) (Trigger.peak U Q) =
    2 * Trigger.speed b U Q (Trigger.peak U Q) * Trigger.amp b U Q (Trigger.peak U Q) +
      powerRadius m := by
  have h : Trigger.beta b U Q (Trigger.peak U Q) = 1/4 := by
    simp [Trigger.beta,Trigger.peak_label,Trigger.gate]
  rw [input_eq,active (pulse_range b U Q hm _).2,pulse,h,Real.sqrt_sq
    (add_nonneg (Trigger.amp_bounds _ _ _ _).1 (by positivity)),Trigger.peak_speed,powerRadius]
  ring

variable (a : Carrier.Pair g l h b U) (s : Solution g) (p : Partition g.geo)
include a s p

theorem envelopes (u : Free g y l h b U Q 0)
    (ht : 0 ≤ x 0) (hd : x ∈ region g.geo d) :
    (y.field d l).e x ≤ 1+b^2*x 0+(Trigger.amp b U Q x)^2 ∧
    exchange b U Q 0 y l h d x ≤ 2*Trigger.speed b U Q x * Trigger.amp b U Q x := by
  have full := fill p s.cover
  have bound : part full b y l x ≤ (Trigger.amp b U Q x)^2 := by
    simpa only [Ignition.here,mul_zero,zero_mul,add_zero] using
      Ignition.upper (trace_along (consistent p s) a s u full x) le_rfl ht
  obtain ⟨hh,_,v⟩ := two_values (consistent p s) a s u full hd
  rw [hh,v]
  refine ⟨add_le_add le_rfl bound,?_⟩
  change input b U Q 0 (part full b y l) x ≤ _
  rw [input_eq]
  exact mul_le_mul_of_nonneg_left ((shape_bounds _).2.trans
    (Real.sqrt_le_iff.mpr ⟨(Trigger.amp_bounds _ _ _ _).1,bound⟩))
    (mul_nonneg zero_le_two (Trigger.speed_nonneg _ _ _ ht))

variable [DecidableEq I]

omit s p [Fintype D] [Fintype I] in
theorem same_exchange (Q ξ : ℝ) (w : Scalar) (d : D) (x : X) :
    exchange b U Q 0 (ComponentControl.diagonal g l h b U Q 0 ξ w) l h d x = input b U Q 0 w x := by
  rw [exchange,ComponentControl.diagonal,(Carrier.cold a _ _ d x).1,(Carrier.hot a _ _ d x).1]
  rfl

theorem lower_energy
    (k : Inputs g (ComponentControl.diagonal g l h b U Q 0 ξ w) l h b U Q 0 ε ξ)
    (u : Free g y l h b U Q 0)
    (r : Together y (ComponentControl.diagonal g l h b U Q 0 ξ w) l h b U Q ξ R B) :
    w (Trigger.terminal U Q) - 1/64 ≤ R := by
  have hx := Trigger.terminal_mem b U Q
  obtain ⟨c,hc⟩ := cut_fill k.sites k.zone k.cover hx
  obtain ⟨d,hd⟩ := fill p s.cover (Trigger.terminal U Q)
  have v := (envelopes a s p u hx.1.1 hd).1
  have j := ((r.1 c d _ hx hc (u.geometry.symm ▸ hd)).1 l (.inl rfl)).1
  rw [ComponentControl.diagonal,(Carrier.cold a _ _ c _).1] at j
  rw [Trigger.amp_center b U Q rfl rfl rfl rfl] at v
  linarith only [v,(abs_le.mp j).2]

theorem lower_power (hm : m ≤ 1/16)
    (k : Inputs g (ComponentControl.diagonal g l h b U Q 0 ξ (pulse b U Q m)) l h b U Q 0 ε ξ)
    (u : Free g y l h b U Q 0)
    (r : Together y (ComponentControl.diagonal g l h b U Q 0 ξ (pulse b U Q m)) l h b U Q ξ R B) :
    powerRadius m ≤ B := by
  have hx := peak_in b U Q
  obtain ⟨c,hc⟩ := cut_fill k.sites k.zone k.cover hx
  obtain ⟨d,hd⟩ := fill p s.cover (Trigger.peak U Q)
  have v := (envelopes a s p u hx.1.1 hd).2
  have j := (r.1 c d _ hx hc (u.geometry.symm ▸ hd)).2
  rw [same_exchange a,pulse_peak _ _ _ hm] at j
  linarith only [v,(abs_le.mp j).2]

theorem realize (he : 0 ≤ ε) (hj : 0 ≤ ξ) (hw : ContDiff ℝ 1 w)
    (h₀ : ∀ x : X, x 0 = 0 → |w x| ≤ η) (h₁ : ∀ x, Trigger.wall b U Q x → w x = 0)
    (hr : ∀ x ∈ Trigger.tube b U Q, |defect b U Q 0 w x| ≤ ε+ξ) :
    let z := ComponentControl.diagonal g l h b U Q 0 ξ w
    Inputs g z l h b U Q 0 ε ξ ∧ Initial z l h b U Q η ∧ FixedWall z l h b U Q := by
  have hz : Trigger.tube b U Q ⊆ g.geo.zone := p.global.symm ▸ subset_univ _
  refine ⟨split_inputs a s p.cells hz he hj hw
    ((tube_rows a s hw _ (input_cont _ _ _ _ hw.continuous) hz).mpr hr),?_,?_⟩
  · intro c i x _ _ ht
    rw [progress_diagonal a]
    exact h₀ x ht
  intro c i x _ _ ht
  rw [progress_diagonal a]
  exact h₁ x ht

end Kasumi.ThermalShadow

namespace Kasumi.ThermalShadow
open Set Filter Topology Coupled General MeasureTheory
open ComponentControl Ignition.Piecewise TransportBound TransportScale TransportLimit
open TransportTransition TransportPlateau

variable {C E D F I : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {g : Flow D F I} {z : Flow C E I} {l h : I} {b U Q δ ε ξ : ℝ}
  {c : C} {d : D} {x : X}

variable [Fintype C] [Fintype D] [Fintype I] {m η τ R : ℝ} {w : Scalar}

variable {y : Flow D F I} {B : ℝ}

variable [DecidableEq I] {P : Flow D F I → Prop}


/-- A singular solution concept may impose extra conditions, provided
it contains all smooth histories and obeys the physical transmission law. -/
structure ClassOf (g : Flow D F I) (l h : I) (b U Q : ℝ)
    (P : Flow D F I → Prop) : Prop where
  inside : ∀ y, P y → Free g y l h b U Q 0
  waits : ∀ w, Ignition.History b U Q 0 w → P (Ignition.trial g l h b U Q 0 w)

def Shadows (P : Flow D F I → Prop) (z : Flow C E I) (l h : I) (b U Q ξ R B : ℝ) :=
  ∃ y, P y ∧ Together y z l h b U Q ξ R B

def Budget (wall : Bool) (g : Flow D F I) (l h : I) (b U Q : ℝ) (P : Flow D F I → Prop)
    (m R B : ℝ) :=
  ∀ η ε ξ : ℝ, 0 ≤ η → 0 ≤ ε → 0 ≤ ξ → η + (ε + ξ) ≤ m →
    ∀ z : Flow D F I, Inputs g z l h b U Q 0 ε ξ → Initial z l h b U Q η →
      (wall = true → FixedWall z l h b U Q) → Shadows P z l h b U Q ξ R B

def FreshBudget (wall : Bool) (g : Flow D F I) (l h : I) (b U Q : ℝ) (P : Flow D F I → Prop)
    (ε ξ R B : ℝ) :=
  ∀ z : Flow D F I, Inputs g z l h b U Q 0 ε ξ → Initial z l h b U Q 0 →
    (wall = true → FixedWall z l h b U Q) → Shadows P z l h b U Q ξ R B

variable (a : Carrier.Pair g l h b U) (s : Solution g) (p : Partition g.geo)
    (j : ClassOf g l h b U Q P)
include a s p j

theorem upper (k : Inputs g z l h b U Q 0 ε ξ) (hi : 0 ≤ η) (he : 0 ≤ ε+ξ)
    (initial : Initial z l h b U Q η) (hm : m ∈ Ioc (0:ℝ) (1/16)) (hb : η+(ε+ξ) ≤ m)
    (hR : tubeRadius m ≤ R) (hB : powerRadius m ≤ B) :
    Shadows P z l h b U Q ξ R B := by
  have hz : Trigger.tube b U Q ⊆ g.geo.zone := p.global.symm ▸ subset_univ _
  obtain ⟨w,hw,u,t⟩ := recover k a s hz hi he initial hm hb
  exact ⟨_,j.waits w hw,enlarge (compare k a hw (short hm) u t) hR hB⟩

theorem positive_tolerance (k : Inputs g z l h b U Q 0 0 0)
    (initial : Initial z l h b U Q 0) (hR : 0 < R) (hB : 0 < B) :
    Shadows P z l h b U Q 0 R B := by
  let r := min (1/4:ℝ) (min R B)
  have h : 0 < r := lt_min (by norm_num) (lt_min hR hB)
  have v : r ≤ 1/4 := min_le_left _ _
  have hv := min_le_right (1/4:ℝ) (min R B)
  have u := pow_le_pow_left₀ h.le v 2
  have m : r^2 ∈ Ioc (0:ℝ) (1/16) := ⟨by positivity,u.trans_eq (by norm_num)⟩
  refine upper a s p j k le_rfl (by norm_num) initial m (by simpa using m.1.le) ?_ ?_
  · rw [tubeRadius,Real.sqrt_sq h.le]
    exact le_trans (b:=r) (by nlinarith only [h,v]) (hv.trans (min_le_left _ _))
  rw [powerRadius,Real.sqrt_sq h.le]
  apply le_trans _ (hv.trans (min_le_right _ _))
  apply mul_le_of_le_one_left h.le
  have t : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  linarith only [t]

theorem budget_iff (wall : Bool) (hm : m ∈ Ioc (0:ℝ) (1/16)) :
    Budget wall g l h b U Q P m R B ↔ tubeRadius m ≤ R ∧ powerRadius m ≤ B := by
  refine ⟨fun r => ?_,fun h η ε ξ hi he hj v z k w _ =>
    upper a s p j k hi (add_nonneg he hj) w hm v h.1 h.2⟩
  have f := realize (Q:=Q) a s p le_rfl le_rfl (pulse_c1 b U Q m)
    (fun _ => pulse_initial _ _ _ hm.1.le) (fun _ => pulse_wall m) (by
      intro x _
      change |Carrier.rate b U (pulse b U Q m) x - Ignition.source b U Q 0 (pulse b U Q m) x| ≤ _
      rw [pulse_rate b U Q hm.2,sub_self,abs_zero,add_zero])
  obtain ⟨y,hy,hr⟩ := r m 0 0 hm.1.le le_rfl le_rfl (by simp) _ f.1 f.2.1 (fun _ => f.2.2)
  have v := lower_energy a s p f.1 (j.inside y hy) hr
  rw [pulse_terminal _ _ _ hm.1.le] at v
  exact ⟨by linarith only [v],lower_power a s p hm.2 f.1 (j.inside y hy) hr⟩

theorem fresh_upper (k : Inputs g z l h b U Q 0 ε ξ)
    (initial : Initial z l h b U Q 0) (he : ε+ξ ∈ Ioc (0:ℝ) (1/64)) :
    Shadows P z l h b U Q ξ (3/4*(ε+ξ)^(2/3:ℝ)) (powerRadius (ε+ξ)) := by
  have hz : Trigger.tube b U Q ⊆ g.geo.zone := p.global.symm ▸ subset_univ _
  obtain ⟨w,hw,u,t⟩ := exact_start k a s hz initial he
  refine ⟨_,j.waits w hw,compare k a hw ?_ u t⟩
  obtain ⟨τ,ht,_,q⟩ := TransportOnset.cube_root he
  rw [← q]
  linarith only [pow_le_pow_left₀ ht.1.le ht.2 2]

theorem fresh_lower (wall : Bool) (he : 0 ≤ ε) (hj : 0 ≤ ξ)
    (hr : ε+ξ ∈ Ioc (0:ℝ) (1/64)) (u : FreshBudget wall g l h b U Q P ε ξ R B) :
    (ε+ξ)^(2/3:ℝ)/4 ≤ R := by
  obtain ⟨τ,ht,t,q⟩ := TransportOnset.cube_root hr
  have f := realize (Q:=Q) (η:=0) a s p he hj (TransportOnset.kick_c1 b U Q ht.1)
    (fun _ hx => by rw [TransportOnset.kick_zero τ (.inl hx),abs_zero])
    (fun _ hx => TransportOnset.kick_zero τ (.inr hx))
    (fun _ _ => (TransportOnset.kick_error _ _ _ ht _).trans_eq t)
  obtain ⟨y,hy,v⟩ := u _ f.1 f.2.1 (fun _ => f.2.2)
  have w := lower_energy a s p f.1 (j.inside y hy) v
  rw [← q]
  linarith only [w,TransportOnset.kick_terminal b U Q ht]

end Kasumi.ThermalShadow

end

#print axioms Kasumi.ThermalShadow.Fits.energies
#print axioms Kasumi.ThermalShadow.signed_traces
#print axioms Kasumi.ThermalShadow.glue_on
#print axioms Kasumi.ThermalShadow.labels_closed
#print axioms Kasumi.ThermalShadow.label_mem
#print axioms Kasumi.ThermalShadow.terminal_measurement
#print axioms Kasumi.ThermalShadow.root_room
#print axioms Kasumi.ThermalShadow.root_subadd
#print axioms Kasumi.ThermalShadow.PairTrace.power
#print axioms Kasumi.ThermalShadow.end_charge
#print axioms Kasumi.ThermalShadow.select_one
#print axioms Kasumi.ThermalShadow.supply
#print axioms Kasumi.ThermalShadow.recover
#print axioms Kasumi.ThermalShadow.fresh
#print axioms Kasumi.ThermalShadow.exact_start
#print axioms Kasumi.ThermalShadow.short
#print axioms Kasumi.ThermalShadow.factor
#print axioms Kasumi.ThermalShadow.caloric
#print axioms Kasumi.ThermalShadow.enlarge
#print axioms Kasumi.ThermalShadow.prescribed
#print axioms Kasumi.ThermalShadow.supply_at
#print axioms Kasumi.ThermalShadow.compare
#print axioms Kasumi.ThermalShadow.peak_in
#print axioms Kasumi.ThermalShadow.pulse_peak
#print axioms Kasumi.ThermalShadow.envelopes
#print axioms Kasumi.ThermalShadow.same_exchange
#print axioms Kasumi.ThermalShadow.lower_energy
#print axioms Kasumi.ThermalShadow.lower_power
#print axioms Kasumi.ThermalShadow.realize
#print axioms Kasumi.ThermalShadow.upper
#print axioms Kasumi.ThermalShadow.positive_tolerance
#print axioms Kasumi.ThermalShadow.budget_iff
#print axioms Kasumi.ThermalShadow.fresh_upper
#print axioms Kasumi.ThermalShadow.fresh_lower
