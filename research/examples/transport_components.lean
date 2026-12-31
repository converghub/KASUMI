import ignition_cells
import transport_envelope

/-! Comparison on finite closed covers and sharp two-energy bounds for independent numerical faults. -/
noncomputable section

namespace Kasumi.ComponentControl
open Set Filter Topology Coupled General MeasureTheory
open Ignition.Piecewise TransportBound TransportScale TransportTransition TransportEnvelope

/-- At a left maximum every extension with negative derivative would
be larger immediately to the left. -/
theorem larger_before {f : ℝ → ℝ} {r s : ℝ} (h : HasDerivAt f r s)
    (hr : r < 0) : ∀ᶠ t in 𝓝[<] s, f s < f t := by
  have a := ((hasDerivAt_iff_tendsto_slope.mp h).mono_left
    (nhdsLT_le_nhdsNE s)).eventually (gt_mem_nhds hr)
  filter_upwards [a,self_mem_nhdsWithin] with t ht hu
  have hn : t < s := hu
  rw [slope_def_field] at ht
  exact sub_pos.mp (by simpa using (div_lt_iff_of_neg (sub_neg.mpr hn)).mp ht)

variable {C I : Type*} [Finite C] [Finite I]

/-- A comparison principle for interacting coordinates on a finite
closed cover. Rates need not match when two regions meet. -/
theorem closed_comparison {A : C → Set ℝ} {T K : ℝ} {f : C → I → ℝ → ℝ}
    (hc : ∀ c, IsClosed (A c))
    (hv : ∀ t ∈ Icc 0 T, ∃ c, t ∈ A c)
    (hf : ∀ c i, ContinuousOn (f c i) (Icc 0 T ∩ A c))
    (hm : ∀ c d i t, t ∈ Icc 0 T → t ∈ A c → t ∈ A d → f c i t = f d i t)
    (hi : ∀ c i, 0 ∈ A c → f c i 0 ≤ 0)
    (step : ∀ c i t, t ∈ Icc 0 T → t ∈ A c → 0 < f c i t →
      (∀ j, f c j t ≤ f c i t) →
      ∃ r, HasDerivAt (f c i) r t ∧ r ≤ K * f c i t) :
    ∀ c i t, t ∈ Icc 0 T → t ∈ A c → f c i t ≤ 0 := by
  let w : ℝ → ℝ := fun t => Real.exp (-(K+1)*t)
  have pw (t) : 0 < w t := Real.exp_pos _
  have dw (t) : HasDerivAt w (w t * -(K+1)) t :=
    (show HasDerivAt (fun x : ℝ => -(K+1)*x) (-(K+1)) t by
      simpa using (hasDerivAt_id' t).const_mul (-(K+1))).exp
  let z (c : C) (i : I) (t : ℝ) := w t * f c i t
  let S := ⋃ c, ⋃ i, z c i '' (Icc 0 T ∩ A c)
  have cs : IsCompact S := isCompact_iUnion fun c => isCompact_iUnion fun i =>
    (isCompact_Icc.inter_right (hc c)).image_of_continuousOn
      ((continuous_iff_continuousAt.mpr fun t => (dw t).continuousAt).continuousOn.mul (hf c i))
  have ins {c : C} {t : ℝ} (i : I) (h : t ∈ Icc 0 T) (k : t ∈ A c) : z c i t ∈ S :=
    mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨i,mem_image_of_mem _ ⟨h,k⟩⟩⟩
  intro c i t ht hx
  by_contra! h
  obtain ⟨m,hm₀,mx⟩ := cs.exists_isMaxOn ⟨_,ins i ht hx⟩ continuousOn_id
  have mp : 0 < m := (mul_pos (pw t) h).trans_le (mx (ins i ht hx))
  obtain ⟨d,rd⟩ := mem_iUnion.mp hm₀
  obtain ⟨j,s,⟨hs,sd⟩,rfl⟩ := mem_iUnion.mp rd
  have jp : 0 < f d j s := pos_of_mul_pos_right mp (pw s).le
  have sp : 0 < s := hs.1.lt_of_ne (fun e => by
    subst s
    exact (not_lt.mpr (hi d j sd)) jp)
  have nearby : ∀ᶠ u in 𝓝[<] s, ∀ b, u ∈ A b → z d j s < z b j u := by
    apply eventually_all.mpr
    intro b
    by_cases sb : s ∈ A b
    · have eq := hm d b j s hs sd sb
      have p := jp.trans_eq eq
      have mxb (v) : f b v s ≤ f b j s := by
        rw [← eq]
        exact le_of_mul_le_mul_left (mx (ins v hs sb)) (pw s)
      obtain ⟨r,dr,k⟩ := step b j s hs sb p mxb
      have neg : w s * -(K+1) * f b j s + w s * r < 0 := by
        have n : r - (K+1) * f b j s < 0 := by linarith only [p,k]
        linarith only [mul_neg_of_pos_of_neg (pw s) n]
      have more := larger_before ((dw s).mul dr) neg
      filter_upwards [more] with u hu _
      unfold z
      rwa [eq]
    have ex : (A b)ᶜ ∈ 𝓝[<] s :=
      mem_nhdsWithin_of_mem_nhds ((hc b).isOpen_compl.mem_nhds sb)
    filter_upwards [ex] with u hu hu' using (hu hu').elim
  obtain ⟨u,k,hu⟩ := (nearby.and (eventually_mem_set.mpr (Ico_mem_nhdsLT sp))).exists
  have ut : u ∈ Icc 0 T := ⟨hu.1,hu.2.le.trans hs.2⟩
  obtain ⟨b,hb⟩ := hv u ut
  exact (not_lt.mpr (mx (ins j ut hb))) (k b hb)

end Kasumi.ComponentControl

namespace Kasumi.ComponentControl
open Set Filter Topology Coupled General MeasureTheory
open Ignition.Piecewise TransportBound TransportScale TransportTransition TransportEnvelope
open TransportPlateau


variable {C I : Type*} {A : C → Set ℝ} {y : C → I → ℝ → ℝ} {δ α ε : ℝ}

/-- The effective input to each rate may use any mixture of the
current coordinates in the same cell. It is enough that the input
lies between two coordinates. Rates, weights and errors may differ. -/
structure Traces (A : C → Set ℝ) (y : C → I → ℝ → ℝ) (δ α ε : ℝ) : Prop where
  closed : ∀ c, IsClosed (A c)
  cover : ∀ t ∈ Icc 0 1, ∃ c, t ∈ A c
  fit : ∀ c d i t, t ∈ Icc 0 1 → t ∈ A c → t ∈ A d → y c i t = y d i t
  zero : ∀ c i, 0 ∈ A c → y c i 0 = 0
  cap : ∀ c i t, t ∈ Icc 0 1 → t ∈ A c → y c i t ≤ 1/4
  rate : ∀ c i t, t ∈ Icc 0 1 → t ∈ A c →
    ∃ r u j k, HasDerivAt (y c i) r t ∧ 0 ≤ r ∧
      y c j t ≤ u ∧ u ≤ y c k t ∧ |r - source δ α t u| ≤ ε

namespace Traces

variable (h : Traces A y δ α ε) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)

include h in
theorem continuous (c : C) (i : I) :
    ContinuousOn (y c i) (Icc 0 1 ∩ A c) := by
  intro t ht
  obtain ⟨_,_,_,_,w,_⟩ := h.rate c i t ht.1 ht.2
  exact w.continuousAt.continuousWithinAt

variable [Finite C] [Finite I]

include h hd ha

theorem upper : ∀ c i t, t ∈ Icc 0 1 → t ∈ A c → y c i t ≤ profile false δ α ε t := by
  let P := profile false δ α ε
  have p := profile_law false hd ha ε
  have bound : ∀ c i t, t ∈ Icc 0 1 → t ∈ A c → y c i t - P t ≤ 0 := by
    refine closed_comparison (K := Trigger.gain δ) (f:=fun c i t => y c i t - P t)
      h.closed h.cover (fun c i => (h.continuous c i).sub p.smooth.continuous.continuousOn)
      (fun c d i t ht w v => congrArg (· - P t) (h.fit c d i t ht w v))
      (fun c i a => by simp only [P,h.zero c i a,p.zero,sub_self,le_refl]) ?_
    intro c i t ht hc hm hg
    dsimp only at hm hg
    obtain ⟨r,u,_,k,g,_,_,uk,er⟩ := h.rate c i t ht hc
    refine ⟨_,g.sub (p.rate _ ht),?_⟩
    have m := source_order ha ht δ (uk.trans ((sub_le_sub_iff_right _).mp (hg k))) (h.cap c i t ht hc)
    have l := (le_abs_self _).trans (drift hd.1 ha ht (y c i t) (P t))
    rw [abs_of_pos hm] at l
    change r - (source δ α t (P t) + ε) ≤ Trigger.gain δ * (y c i t - P t)
    linarith only [m,l,(abs_le.mp er).2]
  exact fun c i t ht hc => sub_nonpos.mp (bound c i t ht hc)

theorem lower : ∀ c i t, t ∈ Icc 0 1 → t ∈ A c → profile true δ α (-ε) t ≤ y c i t := by
  let P := profile true δ α (-ε)
  have p := profile_law true hd ha (-ε)
  have bound : ∀ c i t, t ∈ Icc 0 1 → t ∈ A c → P t - y c i t ≤ 0 := by
    refine closed_comparison (K := Trigger.gain δ) (f:=fun c i t => P t - y c i t)
      h.closed h.cover (fun c i => p.smooth.continuous.continuousOn.sub (h.continuous c i))
      (fun c d i t ht w v => congrArg (P t - ·) (h.fit c d i t ht w v))
      (fun c i a => by simp only [P,h.zero c i a,p.zero,sub_self,le_refl]) ?_
    intro c i t ht hc hm hg
    dsimp only at hm hg
    obtain ⟨r,u,j,k,g,pr,uj,uk,er⟩ := h.rate c i t ht hc
    refine ⟨_,(p.rate _ ht).sub g,?_⟩
    have m := source_order ha ht δ (((sub_le_sub_iff_left _).mp (hg j)).trans uj)
      (uk.trans (h.cap c k t ht hc))
    have l := (le_abs_self _).trans (drift hd.1 ha ht (P t) (y c i t))
    rw [abs_of_pos hm] at l
    change max (source δ α t (P t) + -ε) 0 - r ≤ Trigger.gain δ * (P t - y c i t)
    exact sub_le_iff_le_add.mpr (max_le (by linarith only [m,l,(abs_le.mp er).1])
      (add_nonneg (mul_nonneg (Trigger.gain_nonneg δ) hm.le) pr))
  exact fun c i t ht hc => sub_nonpos.mp (bound c i t ht hc)

theorem estimate (he : 0 ≤ ε) (c : C) (i : I) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hc : t ∈ A c) : |y c i t - target δ α t| ≤ radius true δ ε := by
  have m := (radius_iff true hd ε _).mp (le_refl _)
  have k : y c i t ≤ top true δ ε (matchLevel α t) :=
    le_min (h.cap c i t ht hc) ((h.upper hd ha c i t ht hc).trans (time_upper hd ha he ht))
  refine abs_sub_le_iff.mpr ⟨?_,?_⟩
  · rw [same_target δ α ht]
    exact (sub_le_sub_right k _).trans (max_le_iff.mp (m _ (match_range ha ht))).1
  exact (sub_le_sub_left (h.lower hd ha c i t ht hc) _).trans
    ((low_mono true hd ha he ht end_time ht.2).trans (max_le_iff.mp (m _ ha)).2)

end Traces

end Kasumi.ComponentControl

namespace Kasumi.ComponentControl
open Set Filter Topology Coupled General MeasureTheory
open Ignition.Piecewise TransportBound TransportScale TransportTransition TransportEnvelope
open TransportPlateau


variable {C E I : Type*} [MeasurableSpace E] {m : Geometry C E} {W : Set X} {x : X}
  {c : C} {b U Q : ℝ}

/-- Only the volume inside the observation window is used to
determine which cell traces must be protected. -/
def cut (m : Geometry C E) (W : Set X) : Geometry C E :=
  {m with cell := fun c => m.cell c ∩ W}

theorem on_cut (h : x ∈ region (cut m W) c) : x ∈ region m c :=
  fun r hr => (h r hr).trans_le (measure_mono (fun _ k => ⟨k.1.1,k.2⟩))

theorem cut_upgrade {f : Scalar} {r : ℝ} (hw : MeasurableSet W) (hf : Continuous f)
    (a : ∀ᵐ z ∂volume.restrict (m.cell c), z ∈ W → f z ≤ r)
    (hx : x ∈ region (cut m W) c) : f x ≤ r := by
  have eq : ∀ᵐ y ∂volume.restrict ((cut m W).cell c), max (f y) r = r := by
    change ∀ᵐ y ∂volume.restrict (m.cell c ∩ W), _
    rw [inter_comm,← Measure.restrict_restrict hw,ae_restrict_iff' hw]
    filter_upwards [a] with y hy h using max_eq_right (hy h)
  exact max_eq_right_iff.mp (upgrade (hf.max continuous_const) continuous_const eq hx)

variable [Fintype C]

theorem cut_ae (hm : ∀ c, MeasurableSet (m.cell c)) (hw : MeasurableSet W)
    (hz : W ⊆ m.zone)
    (a : ∀ᵐ z ∂volume.restrict m.zone, ∃! c, z ∈ m.cell c) :
    ∀ᵐ z ∂volume.restrict W, ∃ c, z ∈ region (cut m W) c := by
  have h : ∀ᵐ z ∂volume, ∀ c, z ∈ (cut m W).cell c → z ∈ region (cut m W) c :=
    ae_all_iff.mpr fun c =>
      (ae_restrict_iff' ((hm c).inter hw)).mp (typical (cut m W) c)
  rw [ae_restrict_iff' hw]
  filter_upwards [h,ae_imp_of_ae_restrict a] with z ht hc f
  obtain ⟨d,hd⟩ := (hc (hz f)).exists
  exact ⟨d,ht d ⟨hd,f⟩⟩

theorem cut_fill (hm : ∀ c, MeasurableSet (m.cell c))
    (hz : Trigger.tube b U Q ⊆ m.zone)
    (a : ∀ᵐ z ∂volume.restrict m.zone, ∃! c, z ∈ m.cell c)
    (hx : x ∈ Trigger.tube b U Q) :
    ∃ c, x ∈ region (cut m (Trigger.tube b U Q)) c := by
  let W := Trigger.tube b U Q
  let S := ⋃ c, region (cut m W) c
  have cl : IsClosed S := isClosed_iUnion_of_finite fun _ => region_closed _ _
  have he : ∀ᵐ z ∂volume.restrict W, z ∈ S := by
    filter_upwards [cut_ae hm (Trigger.tube_closed b U Q).measurableSet hz a] with z h
    exact mem_iUnion.mpr h
  apply mem_iUnion.mp
  change x ∈ S
  by_contra k
  have g := (cl.isOpen_compl.inter isOpen_interior).measure_pos volume
    (mem_closure_iff.mp (Trigger.tube_dense b U Q hx) _ cl.isOpen_compl k)
  have e : volume (Sᶜ ∩ W) = 0 := by
    rw [← Measure.restrict_apply cl.measurableSet.compl]
    exact ae_iff.mp he
  exact g.ne' (measure_mono_null (inter_subset_inter_right _ interior_subset) e)


end Kasumi.ComponentControl

namespace Kasumi.ComponentControl
open Set Filter Topology Coupled General MeasureTheory
open Ignition.Piecewise TransportBound TransportScale TransportTransition TransportEnvelope
open TransportPlateau


variable {C E D F I : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {g : Flow D F I} {z : Flow C E I} {l h : I} {b U Q δ ε ξ : ℝ}
  {c : C} {d : D} {x : X}

def index (l h : I) (i : Bool) := if i then h else l

def oriented (i : Bool) (u : ℝ) := if i then -u else u

def progress (b : ℝ) (z : Flow C E I) (l h : I) (c : C) (i : Bool) (x : X) :=
  if i then 1-Ignition.Piecewise.offset b z h c x else Ignition.Piecewise.offset b z l c x

def mix (b : ℝ) (z : Flow C E I) (l h : I) (c : C) (x : X) :=
  (progress b z l h c false x + progress b z l h c true x)/2

/-- Replace just the specific internal energy in a nominal constitutive field. -/
def hybrid (g : Flow D F I) (z : Flow C E I) (d : D) (c : C) (i : I) :=
  {g.field d i with e := (z.field c i).e}

def fluxError (g : Flow D F I) (z : Flow C E I) (d : D) (c : C) (x : X) (i : I) :=
  divergence (z.field c i).total x - divergence (hybrid g z d c i).total x

def inputError (g : Flow D F I) (z : Flow C E I) (l h : I) (b U Q δ : ℝ)
    (d : D) (c : C) (x : X) (i : Bool) :=
  z.input c x (index l h i) - (g.input d x (index l h i) +
    oriented i (exchange b U Q δ z l h c x))

theorem member (l h : I) (i : Bool) : index l h i = l ∨ index l h i = h := by
  cases i <;> simp [index]

theorem exchange_mix (b U Q δ : ℝ) (z : Flow C E I) (l h : I) (c : C) (x : X) :
    exchange b U Q δ z l h c x =
      2*Trigger.speed b U Q x * Trigger.shape δ (mix b z l h c x) := by
  rw [exchange,Trigger.law_shape]
  congr 2
  simp only [mix,progress,Ignition.Piecewise.offset,Bool.false_eq_true,↓reduceIte]
  ring

theorem arc_exchange (b U Q δ : ℝ) (z : Flow C E I) (l h : I) (c : C) (x : X) (t : ℝ) :
    exchange b U Q δ z l h c (arc b U x t) =
      source δ (level b U Q x) t (mix b z l h c (arc b U x t)) := by
  rw [exchange_mix,speed_level,arc_time,show level b U Q (arc b U x t) =
    level b U Q x by rw [level,arc,Trigger.beta_along]; rfl,source,flow]
  ring

theorem exchange_cont (b U Q δ : ℝ)
    (s : ∀ i, ContDiff ℝ 1 (progress b z l h c i)) :
    Continuous (exchange b U Q δ z l h c) := by
  let y : Scalar := mix b z l h c
  have hc : Continuous y := ((s false).continuous.add (s true).continuous).div_const _
  have eq : exchange b U Q δ z l h c = input b U Q δ y := by
    funext v
    rw [input_eq,exchange_mix]
  rw [eq]
  exact input_cont _ _ _ _ hc

theorem rewrite_hybrid (a : Carrier.Pair g l h b U) (d : D) (c : C) (i : Bool) :
    hybrid g z d c (index l h i) =
      Carrier.addE (Ignition.Piecewise.offset b z (index l h i) c) (g.field d (index l h i)) := by
  have eq : (fun v => (g.field d (index l h i)).e v + Ignition.Piecewise.offset b z (index l h i) c v) =
      (z.field c (index l h i)).e := by
    funext v
    unfold Ignition.Piecewise.offset Ignition.base
    rw [a.energy d _ (member l h i) v,add_sub_cancel]
  rw [hybrid,Carrier.addE,eq]

theorem as_offset (b : ℝ) (z : Flow C E I) (l h : I) (c : C) :
    Ignition.Piecewise.offset b z h c = fun x => 1 - progress b z l h c true x := by
  funext v
  simp [progress]

theorem cold_offset (b : ℝ) (z : Flow C E I) (l h : I) (c : C) :
    Ignition.Piecewise.offset b z l c = progress b z l h c false := rfl

theorem offset_c1 (s : ∀ i, ContDiff ℝ 1 (progress b z l h c i)) (i : Bool) :
    ContDiff ℝ 1 (Ignition.Piecewise.offset b z (index l h i) c) := by
  cases i
  · exact s false
  change ContDiff ℝ 1 (Ignition.Piecewise.offset b z h c)
  rw [as_offset b z l h c]
  exact contDiff_const.sub (s true)

theorem progress_rate (s : ∀ i, ContDiff ℝ 1 (progress b z l h c i)) (i : Bool) :
    Carrier.rate b U (Ignition.Piecewise.offset b z (index l h i) c) x =
      oriented i (Carrier.rate b U (progress b z l h c i) x) := by
  cases i
  · rfl
  change Carrier.rate b U (Ignition.Piecewise.offset b z h c) x = -_
  rw [as_offset b z l h c,Carrier.rate_neg b U (s true)]

variable [Fintype I]

theorem energy_split (a : Carrier.Pair g l h b U) (s : ∀ i, ContDiff ℝ 1 (progress b z l h c i))
    (p : Interior g d x) (i : Bool) :
    ((z.atPoint c x (index l h i)).residuals (.inl ())) =
      oriented i (Carrier.rate b U (progress b z l h c i) x - exchange b U Q δ z l h c x) +
      fluxError g z d c x (index l h i) - inputError g z l h b U Q δ d c x i := by
  let w := p.laws (index l h i)
  have base : divergence (g.field d (index l h i)).total x = g.input d x (index l h i) := w.energy
  change divergence (z.field c (index l h i)).total x - z.input c x (index l h i) = _
  rw [fluxError,inputError,rewrite_hybrid a,
    Carrier.total_increment (x:=x) (f:=g.field d (index l h i)) w.regular (offset_c1 s i) w.mass,
    base,Carrier.stream_eq a d (member l h i),Carrier.stream_product,progress_rate s i]
  cases i <;> simp only [oriented,Bool.false_eq_true,↓reduceIte] <;> ring

theorem energy_defect (a : Carrier.Pair g l h b U) (s : ∀ i, ContDiff ℝ 1 (progress b z l h c i))
    (p : Interior g d x) (i : Bool)
    (e : |(z.atPoint c x (index l h i)).residuals (.inl ())| ≤ ε)
    (j : |fluxError g z d c x (index l h i)| + |inputError g z l h b U Q δ d c x i| ≤ ξ) :
    |Carrier.rate b U (progress b z l h c i) x - exchange b U Q δ z l h c x| ≤ ε+ξ := by
  let v := Carrier.rate b U (progress b z l h c i) x - exchange b U Q δ z l h c x
  let f := fluxError g z d c x (index l h i)
  let r := inputError g z l h b U Q δ d c x i
  have t : |oriented i v + f - r| ≤ ε := by
    rwa [energy_split (Q:=Q) (δ:=δ) a s p i] at e
  have o : |v| = |oriented i v| := by cases i <;> simp [oriented]
  rw [show Carrier.rate b U (progress b z l h c i) x - exchange b U Q δ z l h c x = v from rfl,o,
    show oriented i v = (oriented i v + f - r) - (f-r) by ring]
  exact (abs_sub _ _).trans (add_le_add t ((abs_sub _ _).trans j))

end Kasumi.ComponentControl

namespace Kasumi.ComponentControl
open Set Filter Topology Coupled General MeasureTheory
open Ignition.Piecewise TransportBound TransportScale TransportTransition TransportEnvelope
open TransportPlateau


variable {C E D F I : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {g : Flow D F I} {z : Flow C E I} {l h : I} {b U Q δ ε ξ : ℝ}
  {c : C} {d : D} {x : X}

variable [Fintype D] [Fintype C] [Fintype I]

/-- The background and the trial can have different volume partitions
and unrelated surface index types. The budget on the two divergences
and supplies is checked on physical cell intersections. -/
structure Inputs (g : Flow D F I) (z : Flow C E I) (l h : I) (b U Q δ ε ξ : ℝ) : Prop where
  sites : ∀ c, MeasurableSet (z.geo.cell c)
  zone : Trigger.tube b U Q ⊆ z.geo.zone
  cover : ∀ᵐ x ∂volume.restrict z.geo.zone, ∃! c, x ∈ z.geo.cell c
  smooth : ∀ c i, ContDiff ℝ 1 (progress b z l h c i)
  common : ∀ c d i x, x ∈ Trigger.tube b U Q →
    x ∈ region (cut z.geo (Trigger.tube b U Q)) c →
    x ∈ region (cut z.geo (Trigger.tube b U Q)) d →
    progress b z l h c i x = progress b z l h d i x
  rows : RowsOn z (Trigger.tube b U Q) ε
  costs : ∀ c, ∀ᵐ x ∂volume.restrict (z.geo.cell c), x ∈ Trigger.tube b U Q →
    ∀ d, x ∈ g.geo.cell d → ∀ i,
      |fluxError g z d c x (index l h i)| + |inputError g z l h b U Q δ d c x i| ≤ ξ

namespace Inputs

variable (k : Inputs g z l h b U Q δ ε ξ) (a : Carrier.Pair g l h b U)
    (s : Solution g) (hz : Trigger.tube b U Q ⊆ g.geo.zone)

include k

include a s hz

omit [Fintype C] in
theorem defect_bound (i : Bool) (hc : x ∈ region (cut z.geo (Trigger.tube b U Q)) c) :
    |Carrier.rate b U (progress b z l h c i) x - exchange b U Q δ z l h c x| ≤ ε + ξ := by
  have ha : ∀ᵐ y ∂volume, ∀ d, y ∈ g.geo.cell d → Interior g d y :=
    ae_all_iff.mpr fun d => ae_imp_of_ae_restrict (s.interior d)
  refine cut_upgrade (Trigger.tube_closed _ _ _).measurableSet
    ((Carrier.rate_cont b U (k.smooth c i)).sub
      (exchange_cont b U Q δ (k.smooth c))).abs ?_ hc
  filter_upwards [ae_restrict_of_ae ha,ae_restrict_of_ae (ae_imp_of_ae_restrict s.cover),
    k.rows c,k.costs c] with y hy ht h₁ h₂ hm
  obtain ⟨d,hd⟩ := (ht (hz hm)).exists
  exact energy_defect a (k.smooth c) (hy d hd) i (h₁ hm _ _) (h₂ hm d hd i)

end Inputs

structure Check (g : Flow D F I) (z : Flow C E I) (l h : I) (b U Q δ ε ξ : ℝ) : Prop extends Inputs g z l h b U Q δ ε ξ where
  initial : ∀ c i x, x ∈ Trigger.tube b U Q →
    x ∈ region (cut z.geo (Trigger.tube b U Q)) c → x 0 = 0 → progress b z l h c i x = 0
  limit : ∀ c i, ∀ᵐ x ∂volume.restrict (z.geo.cell c), x ∈ Trigger.tube b U Q →
    progress b z l h c i x ≤ 1/4 ∧ 0 ≤ Carrier.rate b U (progress b z l h c i) x

namespace Check

variable (k : Check g z l h b U Q δ ε ξ) (a : Carrier.Pair g l h b U)
    (s : Solution g) (hz : Trigger.tube b U Q ⊆ g.geo.zone)

include k

omit [Fintype D] [Fintype C] in
theorem cap (i : Bool) (hc : x ∈ region (cut z.geo (Trigger.tube b U Q)) c) :
    progress b z l h c i x ≤ 1/4 := by
  refine cut_upgrade (Trigger.tube_closed _ _ _).measurableSet (k.smooth c i).continuous ?_ hc
  filter_upwards [k.limit c i] with y h₀ ht using (h₀ ht).1

omit [Fintype D] [Fintype C] in
theorem increasing (i : Bool) (hc : x ∈ region (cut z.geo (Trigger.tube b U Q)) c) :
    0 ≤ Carrier.rate b U (progress b z l h c i) x := by
  apply neg_nonpos.mp
  refine cut_upgrade (Trigger.tube_closed _ _ _).measurableSet
    (Carrier.rate_cont b U (k.smooth c i)).neg ?_ hc
  filter_upwards [k.limit c i] with y h₀ ht using neg_nonpos.mpr (h₀ ht).2

include a s hz

theorem traces (hx : x ∈ Trigger.tube b U Q) :
    Traces (fun c => arc b U x ⁻¹' region (cut z.geo (Trigger.tube b U Q)) c)
      (fun c i => progress b z l h c i ∘ arc b U x) δ (level b U Q x) (ε+ξ) where
  closed _ := (region_closed _ _).preimage (arc_cont _ _ _)
  cover _ ht := cut_fill k.sites k.zone k.cover (TransportLimit.inside hx ht)
  fit c d i _ ht u v := k.common c d i _ (TransportLimit.inside hx ht) u v
  zero c i hc := k.initial c i _
    (TransportLimit.inside hx (left_mem_Icc.mpr zero_le_one)) hc (arc_time _ _ _ _)
  cap _ i _ _ hc := k.cap i hc
  rate c i t _ hc := by
    let v := arc b U x t
    let f := progress b z l h c
    have m : |Carrier.rate b U (f i) v - source δ (level b U Q x) t (mix b z l h c v)| ≤ ε+ξ := by
      rw [← arc_exchange]
      exact k.defect_bound a s hz i hc
    rcases le_total (f false v) (f true v) with w|w
    · exact ⟨_,_,false,true,arc_value b U (k.smooth c i) x t,k.increasing i hc,
        (show f false v ≤ (f false v + f true v)/2 by linarith),
        (show (f false v + f true v)/2 ≤ f true v by linarith),m⟩
    exact ⟨_,_,true,false,arc_value b U (k.smooth c i) x t,k.increasing i hc,
      (show f true v ≤ (f false v + f true v)/2 by linarith),
      (show (f false v + f true v)/2 ≤ f false v by linarith),m⟩

theorem estimate (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε+ξ)
    (hx : x ∈ Trigger.tube b U Q) (hc : x ∈ region (cut z.geo (Trigger.tube b U Q)) c)
    (i : Bool) : |progress b z l h c i x - Trigger.path b U Q δ x| ≤ radius true δ (ε+ξ) := by
  have ht : arc b U x (x 0) ∈ region (cut z.geo (Trigger.tube b U Q)) c := by rwa [arc_here]
  have r := (k.traces a s hz hx).estimate hd (level_range _ _ _ _) he c i hx.1 ht
  simpa only [Function.comp_apply,arc_here,target_level] using r

theorem energies (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε+ξ)
    (hx : x ∈ Trigger.tube b U Q) (hc : x ∈ region (cut z.geo (Trigger.tube b U Q)) c) :
    |(z.field c l).e x - (1+b^2*x 0+Trigger.path b U Q δ x)| ≤ radius true δ (ε+ξ) ∧
    |(z.field c h).e x - (2+b^2*x 0-Trigger.path b U Q δ x)| ≤ radius true δ (ε+ξ) := by
  have lo := k.estimate a s hz hd he hx hc false
  have hi := k.estimate a s hz hd he hx hc true
  simp only [progress,Bool.false_eq_true,↓reduceIte,Ignition.Piecewise.offset,Ignition.base] at lo hi
  constructor
  · rw [← sub_sub]
    exact lo
  rw [abs_sub_comm,show 2+b^2*x 0-Trigger.path b U Q δ x-(z.field c h).e x =
    1-((z.field c h).e x-(1+b^2*x 0))-Trigger.path b U Q δ x by ring]
  exact hi

end Check

end Kasumi.ComponentControl

namespace Kasumi.ComponentControl
open Set Filter Topology Coupled General MeasureTheory
open Ignition.Piecewise TransportBound TransportScale TransportTransition TransportEnvelope
open TransportPlateau


variable {C E D F I : Type*} [MeasurableSpace E] [MeasurableSpace F]
  {g : Flow D F I} {z : Flow C E I} {l h : I} {b U Q δ ε ξ : ℝ}
  {c : C} {d : D} {x : X}

def portion (ξ v : ℝ) := max (-ξ) (min ξ v)

theorem split_budget (he : 0 ≤ ε) (hj : 0 ≤ ξ) {t : ℝ} (ht : |t| ≤ ε+ξ) :
    |portion ξ t| ≤ ξ ∧ |t - portion ξ t| ≤ ε := by
  obtain ⟨n,m⟩ := abs_le.mp ht
  simp only [abs_le,portion,max_def,min_def]
  split_ifs <;> constructor <;> constructor <;> linarith

def adjusted (b U Q δ ξ : ℝ) (w : Scalar) (x : X) :=
  input b U Q δ w x + portion ξ (defect b U Q δ w x)

variable {w : Scalar}

theorem adjusted_cont (hw : ContDiff ℝ 1 w) (b U Q δ ξ : ℝ) :
    Continuous (adjusted b U Q δ ξ w) :=
  (input_cont _ _ _ _ hw.continuous).add
    (continuous_const.max (continuous_const.min (defect_cont _ _ _ _ hw)))

variable [DecidableEq I]

def diagonal (g : Flow D F I) (l h : I) (b U Q δ ξ : ℝ) (w : Scalar) :=
  Carrier.shift g l h w (adjusted b U Q δ ξ w)

theorem progress_diagonal (a : Carrier.Pair g l h b U) (Q δ ξ : ℝ)
    (w : Scalar) (d : D) (i : Bool) :
    progress b (diagonal g l h b U Q δ ξ w) l h d i = w := by
  funext v
  cases i
  · simp only [progress,Ignition.Piecewise.offset,diagonal,Ignition.base,
      Bool.false_eq_true,↓reduceIte,(Carrier.cold a _ _ d v).1]
    ring
  simp only [progress,Ignition.Piecewise.offset,diagonal,Ignition.base,↓reduceIte,
    (Carrier.hot a _ _ d v).1]
  ring

theorem input_diagonal (a : Carrier.Pair g l h b U) (Q δ ξ : ℝ)
    (w : Scalar) (d : D) (x : X) (i : Bool) :
    |inputError g (diagonal g l h b U Q δ ξ w) l h b U Q δ d d x i| =
      |portion ξ (defect b U Q δ w x)| := by
  let r := adjusted b U Q δ ξ w
  have m : exchange b U Q δ (diagonal g l h b U Q δ ξ w) l h d x = input b U Q δ w x := by
    rw [exchange,diagonal,(Carrier.cold a _ _ d x).1,(Carrier.hot a _ _ d x).1]
    rfl
  rw [inputError,m]
  cases i
  · change |(Carrier.shift g l h w r).input d x l - (g.input d x l + input b U Q δ w x)| = _
    rw [(Carrier.cold a _ _ d x).2.1]
    simp [r,adjusted]
  change |(Carrier.shift g l h w r).input d x h - (g.input d x h + -input b U Q δ w x)| = _
  rw [(Carrier.hot a _ _ d x).2.1,show g.input d x h - r x - (g.input d x h + -input b U Q δ w x) =
    -portion ξ (defect b U Q δ w x) by unfold r adjusted; ring,abs_neg]

theorem flux_diagonal (g : Flow D F I) (l h : I) (b U Q δ ξ : ℝ)
    (w : Scalar) (d : D) (x : X) (i : I) :
    fluxError g (diagonal g l h b U Q δ ξ w) d d x i = 0 :=
  sub_self _


variable [Fintype D] [Fintype I]

theorem split_inputs (a : Carrier.Pair g l h b U) (s : Solution g)
    (sites : ∀ d, MeasurableSet (g.geo.cell d))
    (hz : Trigger.tube b U Q ⊆ g.geo.zone)
    (he : 0 ≤ ε) (hj : 0 ≤ ξ) (hw : ContDiff ℝ 1 w)
    (hr : admissible g l h b U Q δ (ε+ξ) w) :
    Inputs g (diagonal g l h b U Q δ ξ w) l h b U Q δ ε ξ := by
  have k := (tube_rows a s hw _ (input_cont b U Q δ hw.continuous) hz).mp hr
  have v (x) (hx : x ∈ Trigger.tube b U Q) :=
    split_budget (t:=defect b U Q δ w x) he hj (k x hx)
  refine ⟨sites,hz,s.cover,?_,?_,?_,?_⟩
  · intro d i
    rw [progress_diagonal a]
    exact hw
  · intro c d i x _ _ _
    rw [progress_diagonal a,progress_diagonal a]
  · refine (tube_rows a s hw _ (adjusted_cont hw b U Q δ ξ) hz).mpr ?_
    intro x hx
    rw [adjusted,← sub_sub]
    exact (v x hx).2
  intro c
  change ∀ᵐ x ∂volume.restrict (g.geo.cell c), _
  filter_upwards [ae_restrict_mem (sites c),ae_restrict_of_ae (ae_imp_of_ae_restrict s.cover)]
    with x cx hx wx d dx i
  have e := (hx (hz wx)).unique cx dx
  subst d
  rw [flux_diagonal,input_diagonal a,abs_zero,zero_add]
  exact (v x wx).1

theorem split_trial (a : Carrier.Pair g l h b U) (s : Solution g)
    (sites : ∀ d, MeasurableSet (g.geo.cell d))
    (hz : Trigger.tube b U Q ⊆ g.geo.zone)
    (he : 0 ≤ ε) (hj : 0 ≤ ξ) (hw : ContDiff ℝ 1 w)
    (initial : ∀ x : X, x 0 = 0 → w x = 0)
    (cap : ∀ x ∈ Trigger.tube b U Q, w x ≤ 1/4)
    (inc : ∀ x ∈ Trigger.tube b U Q, 0 ≤ Carrier.rate b U w x)
    (hr : admissible g l h b U Q δ (ε+ξ) w) :
    Check g (diagonal g l h b U Q δ ξ w) l h b U Q δ ε ξ := by
  refine ⟨split_inputs a s sites hz he hj hw hr,?_,?_⟩
  · intro c i x _ _ ht
    rw [progress_diagonal a]
    exact initial x ht
  · intro c i
    rw [progress_diagonal a]
    exact Eventually.of_forall fun x hx => ⟨cap _ hx,inc _ hx⟩

def FixedWall (z : Flow C E I) (l h : I) (b U Q : ℝ) :=
  ∀ c i x, x ∈ Trigger.tube b U Q → x ∈ region (cut z.geo (Trigger.tube b U Q)) c →
    Trigger.wall b U Q x → progress b z l h c i x = 0

def protects (fixWall : Bool) (g : Flow D F I) (l h : I) (b U Q δ ε ξ R : ℝ) :=
  ∀ z : Flow D F I, Check g z l h b U Q δ ε ξ → (fixWall = true → FixedWall z l h b U Q) →
    ∀ c x, x ∈ Trigger.tube b U Q → x ∈ region (cut z.geo (Trigger.tube b U Q)) c →
      ∀ i, |progress b z l h c i x - Trigger.path b U Q δ x| ≤ R

variable {R : ℝ}

theorem sharp_iff (fixWall : Bool) (a : Carrier.Pair g l h b U) (s : Solution g)
    (sites : ∀ d, MeasurableSet (g.geo.cell d))
    (hz : Trigger.tube b U Q ⊆ g.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) (hj : 0 ≤ ξ) :
    protects fixWall g l h b U Q δ ε ξ R ↔ radius true δ (ε+ξ) ≤ R := by
  refine ⟨fun f => ?_,fun r z k _ c x hx hc i =>
    (k.estimate a s hz hd (add_nonneg he hj) hx hc i).trans r⟩
  apply (uniform_iff true a s hz hd (add_nonneg he hj)).mp
  change Constrained g l h b U Q δ (ε+ξ) R
  intro w hw t
  have p := split_trial a s sites hz he hj hw.smooth hw.zero
    (fun x hx => (hw.range x hx).2) hw.inc t
  have fw : FixedWall (diagonal g l h b U Q δ ξ w) l h b U Q := by
    intro c i x _ _ h₀
    rw [progress_diagonal a,hw.wall _ h₀]
  filter_upwards [ae_restrict_mem (Trigger.tube_closed _ _ _).measurableSet] with x hx
  obtain ⟨c,hc⟩ := cut_fill p.sites p.zone p.cover hx
  have h₁ := f _ p (fun _ => fw) c x hx hc false
  rwa [progress_diagonal a] at h₁

theorem optimal (fixWall : Bool) (a : Carrier.Pair g l h b U) (s : Solution g)
    (sites : ∀ d, MeasurableSet (g.geo.cell d))
    (hz : Trigger.tube b U Q ⊆ g.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) (hj : 0 ≤ ξ) :
    IsLeast {R | protects fixWall g l h b U Q δ ε ξ R} (radius true δ (ε+ξ)) :=
  ⟨(sharp_iff fixWall a s sites hz hd he hj).mpr le_rfl,fun _ => (sharp_iff fixWall a s sites hz hd he hj).mp⟩

end Kasumi.ComponentControl

end

#print axioms Kasumi.ComponentControl.larger_before
#print axioms Kasumi.ComponentControl.closed_comparison
#print axioms Kasumi.ComponentControl.Traces.continuous
#print axioms Kasumi.ComponentControl.Traces.upper
#print axioms Kasumi.ComponentControl.Traces.lower
#print axioms Kasumi.ComponentControl.Traces.estimate
#print axioms Kasumi.ComponentControl.on_cut
#print axioms Kasumi.ComponentControl.cut_upgrade
#print axioms Kasumi.ComponentControl.cut_ae
#print axioms Kasumi.ComponentControl.cut_fill
#print axioms Kasumi.ComponentControl.member
#print axioms Kasumi.ComponentControl.exchange_mix
#print axioms Kasumi.ComponentControl.arc_exchange
#print axioms Kasumi.ComponentControl.exchange_cont
#print axioms Kasumi.ComponentControl.rewrite_hybrid
#print axioms Kasumi.ComponentControl.as_offset
#print axioms Kasumi.ComponentControl.cold_offset
#print axioms Kasumi.ComponentControl.offset_c1
#print axioms Kasumi.ComponentControl.progress_rate
#print axioms Kasumi.ComponentControl.energy_split
#print axioms Kasumi.ComponentControl.energy_defect
#print axioms Kasumi.ComponentControl.Inputs.defect_bound
#print axioms Kasumi.ComponentControl.Check.cap
#print axioms Kasumi.ComponentControl.Check.increasing
#print axioms Kasumi.ComponentControl.Check.traces
#print axioms Kasumi.ComponentControl.Check.estimate
#print axioms Kasumi.ComponentControl.Check.energies
#print axioms Kasumi.ComponentControl.split_budget
#print axioms Kasumi.ComponentControl.adjusted_cont
#print axioms Kasumi.ComponentControl.progress_diagonal
#print axioms Kasumi.ComponentControl.input_diagonal
#print axioms Kasumi.ComponentControl.flux_diagonal
#print axioms Kasumi.ComponentControl.split_inputs
#print axioms Kasumi.ComponentControl.split_trial
#print axioms Kasumi.ComponentControl.sharp_iff
#print axioms Kasumi.ComponentControl.optimal
