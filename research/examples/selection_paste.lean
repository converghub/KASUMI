import selection_classify
import selection_curve
import transport_selector
import selection_weak
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Lipschitz laws with one-sided control of smooth delays, weak feedback,
and independent past and future histories. The weak equation imposes the
initial value on both branches, with no measure concentrated at time zero. -/
noncomputable section

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

def Rounded (δ : ℝ) (θ η : Vec → ℝ) :=
  Range η ∧ ContDiff ℝ 1 η ∧ ∀ y, θ y ≤ η y ∧ η y-θ y ≤ δ

theorem round_exists (hd : 0 < δ) (hc : Canonical θ) :
    ∃ η, Rounded δ θ η := by
  have h : Continuous (fun y => 1/4 - θ y) := continuous_const.sub hc.continuous
  obtain ⟨μ,hs,hp,hl,hu⟩ := TransportSelector.selectBelow h (fun y =>
    ⟨sub_nonneg.mpr (cap_delay hc y).2,sub_le_self _ (cap_delay hc y).1⟩) hd
  refine ⟨fun y => 1/4-μ y,?_,contDiff_const.sub hs,?_⟩
  · intro y
    exact ⟨sub_nonneg.mpr ((hl y).trans (sub_le_self _ (hc.delay y).1)),sub_le_self _ (hp y)⟩
  · intro y
    constructor <;> linarith only [hl y,hu y]

theorem family_exists (hc : Canonical θ) :
    ∃ Θ : ℝ → Vec → ℝ, ∀ d > 0, Rounded d θ (Θ d) := by
  choose! Θ h using (fun d : ℝ => fun hd : 0 < d => round_exists hd hc)
  exact ⟨Θ,h⟩

theorem rounded_energy (b U Q : ℝ) (hd : 0 < δ) (hc : Canonical θ)
    (hr : Rounded δ θ η) (x : X) :
    |path b U Q δ η x - Ignition.wait b U Q θ x| ≤ δ/2 := by
  have ha := Trigger.amp_bounds b U Q x
  obtain ⟨hl,hu⟩ := hr.2.2 (Trigger.label b U Q x)
  have h := state_round_up hd (hc.delay _).1 hl ha.1
  rw [max_eq_left hu] at h
  exact h.trans (by nlinarith only [ha.2,hd])

def supplyTolerance (δ : ℝ) := (3*Real.sqrt 3/16)*(δ+Real.sqrt δ/4)

theorem seed_majorant (hc : Canonical θ) (hd : 0 < δ) (y : Vec) :
    δ + Real.sqrt (θ y*δ)/2 ≤ δ+Real.sqrt δ/4 := by
  have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (cap_delay hc y).2 hd.le)
  rw [show (1:ℝ)/4 = (1/2:ℝ)^2 by norm_num,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)] at h
  linarith only [h]

theorem rounded_power (b U Q : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/8) (hc : Canonical θ)
    (hr : Rounded δ θ η) (x : X) :
    |source b U Q δ η (path b U Q δ η) x -
      Ignition.source b U Q 0 (Ignition.wait b U Q θ) x| ≤ supplyTolerance δ := by
  have ha := Trigger.amp_bounds b U Q x
  obtain ⟨hl,hk⟩ := hr.2.2 (Trigger.label b U Q x)
  have h := velocity_round_up hd (hc.delay _).1 hl ha.1
  rw [path_source b U Q hd hu (fun y => (hr.1 y).1),wait_power b U Q hc,← mul_sub,
    abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),supplyTolerance]
  exact mul_le_mul (by linarith only [Trigger.speed_sharp b U Q x]) (h.trans
    (max_le (seed_majorant hc hd _) (hk.trans (le_add_of_nonneg_right (by positivity)))))
    (abs_nonneg _) (by positivity)

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

def WeakIVP (b U : ℝ) (F : Response) (w : Scalar) : Prop :=
  Continuous w ∧ Init w ∧ WeakTransport b U w (applied b F w)

variable {F : Response}

theorem weak_iff (hf : ContinuousLaw F) :
    WeakIVP b U F w ↔ Continuous w ∧ Init w ∧ Characteristic b U F w := by
  constructor
  · rintro ⟨hw,hi,h⟩
    exact ⟨hw,hi,(transport_iff b U hw (applied_continuous _ hf hw)).mp h⟩
  rintro ⟨hw,hi,h⟩
  exact ⟨hw,hi,(transport_iff b U hw (applied_continuous _ hf hw)).mpr h⟩

theorem singular_classification (h : WeakIVP b U (Trigger.law b U Q 0) w) :
    ∃! θ, Canonical θ ∧ Represents b U Q w θ := by
  obtain ⟨hw,hi,hj⟩ := (weak_iff (Trigger.law_continuous _ _ _ _)).mp h
  exact classify (singular_tracks hj hw hi)

theorem singular_exists (b U Q : ℝ) (h : Canonical θ) :
    WeakIVP b U (Trigger.law b U Q 0) (Ignition.wait b U Q θ) :=
  (weak_iff (Trigger.law_continuous _ _ _ _)).mpr
    ⟨hold_cont _ _ _ h,fun _ hx => hold_zero _ _ _ h (.inl hx),hold_derivative _ _ _ h⟩

theorem weak_unique (hc : ContinuousLaw F) (hf : Regular F) (h : WeakIVP b U F w)
    (k : WeakIVP b U F v) : w = v :=
  characteristic_unique hf ((weak_iff hc).mp h).2.2 ((weak_iff hc).mp k).2.2
    fun x hx => (h.2.1 x hx).trans (k.2.1 x hx).symm

theorem selected_path (b U Q : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/8) (hr : Range θ)
    (ht : Continuous θ) :
    WeakIVP b U (law b U Q δ θ) (path b U Q δ θ) :=
  (weak_iff (law_continuous b U Q hd (fun y => (hr y).1) ht)).mpr
    ⟨path_cont b U Q hd hr ht,path_init b U Q hd hr,path_characteristic b U Q hd hu hr⟩

theorem selected_unique (b U Q : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/8) (hr : Range θ)
    (ht : Continuous θ) : ∃! w, WeakIVP b U (law b U Q δ θ) w :=
  ⟨_,selected_path b U Q hd hu hr ht,fun _ h => weak_unique
    (law_continuous b U Q hd (fun y => (hr y).1) ht)
    (regular b U Q hd hu hr) h (selected_path b U Q hd hu hr ht)⟩

theorem closed_weak {ι : Type*} {p : Filter ι} [p.NeBot] {W : ι → Scalar} {L : ι → Response}
    (hc : ContinuousLaw F)
    (h : TendstoLocallyUniformly (fun i => Flat (L i)) (Flat F) p)
    (k : TendstoLocallyUniformly W w p)
    (he : ∀ᶠ i in p, ContinuousLaw (L i) ∧ WeakIVP b U (L i) (W i)) :
    WeakIVP b U F w :=
  (weak_iff hc).mpr (characteristic_closed hc h k (he.mono fun _ hi =>
    (weak_iff hi.1).mp hi.2))

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

def reverseTime (b U : ℝ) (x : X) := Ignition.line b U x (-x 0)

theorem reverse_cont (b U : ℝ) : Continuous (reverseTime b U) :=
  (line_cont b U).comp (continuous_id.prodMk (continuous_apply (0 : Slot)).neg)

theorem reverse_clock (b U : ℝ) (x : X) : reverseTime b U x 0 = -x 0 :=
  Ignition.clock _ _ _ _

theorem reverse_line (b U t : ℝ) (x : X) :
    reverseTime b U (Ignition.line b U x t) = Ignition.line b U x (-t) := by
  rw [reverseTime,Ignition.clock,line_repeat]

theorem reverse_involution (b U : ℝ) (x : X) :
    reverseTime b U (reverseTime b U x) = x := by
  unfold reverseTime
  rw [Ignition.clock,neg_neg,line_repeat,Ignition.here]

theorem reverse_speed (b U Q : ℝ) (x : X) :
    Trigger.speed b U Q (reverseTime b U x) = - Trigger.speed b U Q x := by
  rw [Trigger.speed,reverse_clock,Trigger.speed,Trigger.beta,reverseTime,Ignition.keep,Trigger.beta,
    neg_sq]
  ring

theorem reverse_wait (b U Q : ℝ) (θ : Vec → ℝ) (x : X) :
    Ignition.wait b U Q θ (reverseTime b U x) = Ignition.wait b U Q θ x := by
  simp only [Ignition.wait,Trigger.amp,Trigger.beta,reverseTime,Ignition.keep,Ignition.clock,neg_sq]

theorem reverse_applied (b U Q : ℝ) (w : Scalar) (x : X) :
    applied b (Trigger.law b U Q 0) (w ∘ reverseTime b U) x =
      - applied b (Trigger.law b U Q 0) w (reverseTime b U x) := by
  change Ignition.source b U Q 0 (w ∘ reverseTime b U) x = - Ignition.source b U Q 0 w (reverseTime b U x)
  rw [Ignition.scalar,Ignition.scalar,reverse_speed,Function.comp_apply,Ignition.current,
    Ignition.current]
  ring

theorem reverse_weak (h : WeakIVP b U (Trigger.law b U Q 0) w) :
    WeakIVP b U (Trigger.law b U Q 0) (w ∘ reverseTime b U) := by
  have k := weak_iff (b := b) (U := U) (w := w) (Trigger.law_continuous b U Q 0)
  refine (weak_iff (Trigger.law_continuous _ _ _ _)).mpr
    ⟨h.1.comp (reverse_cont _ _),fun x hx => h.2.1 _ (by rw [reverse_clock,hx,neg_zero]),?_⟩
  intro x t
  rw [reverse_applied,reverse_line]
  simp only [Function.comp_apply,reverse_line]
  apply (((k.mp h).2.2 x (-t)).comp t (hasDerivAt_id' t).neg).congr_deriv
  ring

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

def splice {α : Type*} (w v : X → α) (x : X) := if 0 ≤ x 0 then w x else v x

theorem splice_right {α : Type*} (w v : X → α) (hx : 0 ≤ x 0) :
    splice w v x = w x := if_pos hx

theorem splice_left {α : Type*} {w v : X → α} (h : ∀ z, z 0 = 0 → w z = v z)
    (hx : x 0 ≤ 0) : splice w v x = v x := by
  rcases eq_or_lt_of_le hx with he|he
  · rw [splice_right _ _ he.ge,h _ he]
  exact if_neg (not_le.mpr he)

theorem splice_cont {α : Type*} [TopologicalSpace α] {w v : X → α}
    (hw : Continuous w) (hv : Continuous v) (h : ∀ z, z 0 = 0 → w z = v z) :
    Continuous (splice w v) :=
  hw.if_le hv continuous_const (continuous_apply (0:Slot)) fun z hz => h z hz.symm

theorem splice_grad (hw : Differentiable ℝ w) (hv : Differentiable ℝ v)
    (h : ∀ z, z 0 = 0 → w z = v z) (g : ∀ z, z 0 = 0 → fderiv ℝ w z = fderiv ℝ v z)
    (x : X) : HasFDerivAt (splice w v) (splice (fderiv ℝ w) (fderiv ℝ v) x) x := by
  rcases lt_trichotomy 0 (x 0) with hp|hp|hp
  · rw [splice_right _ _ hp.le]
    exact (hw x).hasFDerivAt.congr_of_eventuallyEq
      (((show Continuous (fun x : X => x 0) from continuous_apply 0).tendsto x).eventually
        (lt_mem_nhds hp) |>.mono fun _ hy => splice_right _ _ (le_of_lt hy))
  · rw [splice_right _ _ hp.le,← hasFDerivWithinAt_univ,
      show (univ : Set X) = {z | 0 ≤ z 0} ∪ {z | z 0 ≤ 0} by
        ext z
        exact iff_of_true trivial (le_total 0 (z 0))]
    apply HasFDerivWithinAt.union
    · exact (hw x).hasFDerivAt.hasFDerivWithinAt.congr
        (fun _ hy => splice_right _ _ hy) (splice_right _ _ hp.le)
    · rw [g _ hp.symm]
      exact (hv x).hasFDerivAt.hasFDerivWithinAt.congr
        (fun _ hy => splice_left h hy) (splice_left h hp.ge)
  · rw [splice_left g hp.le]
    exact (hv x).hasFDerivAt.congr_of_eventuallyEq
      (((show Continuous (fun x : X => x 0) from continuous_apply 0).tendsto x).eventually
        (gt_mem_nhds hp) |>.mono fun _ hy => splice_left h (le_of_lt hy))

theorem splice_c1 (hw : ContDiff ℝ 1 w) (hv : ContDiff ℝ 1 v)
    (h : ∀ z, z 0 = 0 → w z = v z) (g : ∀ z, z 0 = 0 → fderiv ℝ w z = fderiv ℝ v z) :
    ContDiff ℝ 1 (splice w v) := by
  obtain ⟨dw,cw⟩ := contDiff_one_iff_fderiv.mp hw
  obtain ⟨dv,cv⟩ := contDiff_one_iff_fderiv.mp hv
  have e := splice_grad dw dv h g
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (e x).differentiableAt,?_⟩
  rw [show fderiv ℝ (splice w v) = _ from funext fun x => (e x).fderiv]
  exact splice_cont cw cv g

theorem initial_grad (h : Init w) (hp : ∀ y, 0 ≤ w y) (hx : x 0 = 0) :
    fderiv ℝ w x = 0 := by
  have hh : IsLocalMin w x := .of_forall fun y => by rw [h x hx];exact hp y
  exact hh.fderiv_eq_zero

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

variable {F G : Response}

theorem splice_law (hf : ContinuousLaw F) (hg : ContinuousLaw G)
    (h : ∀ x, x 0 = 0 → F x = G x) : ContinuousLaw (splice F G) := by
  unfold ContinuousLaw
  simp only [splice,ite_apply]
  exact Continuous.if_le hf hg continuous_const ((continuous_apply 0).comp continuous_fst)
    fun z hz => by rw [h _ hz.symm]

theorem splice_applied (b : ℝ) (F G : Response) (w v : Scalar) :
    applied b (splice F G) (splice w v) = splice (applied b F w) (applied b G v) := by
  funext x
  by_cases hx : 0 ≤ x 0 <;> simp only [applied,rhs,splice,hx,↓reduceIte]

theorem splice_derivative {J H : Scalar} (h : ∀ z, z 0 = 0 → w z = v z)
    (g : ∀ z, z 0 = 0 → J z = H z)
    (hw : ∀ t, HasDerivAt (fun s => w (Ignition.line b U x s)) (J (Ignition.line b U x t)) t)
    (hv : ∀ t, HasDerivAt (fun s => v (Ignition.line b U x s)) (H (Ignition.line b U x t)) t)
    (t : ℝ) : HasDerivAt (fun s => splice w v (Ignition.line b U x s))
      (splice J H (Ignition.line b U x t)) t := by
  have hp (r : ℝ) : 0 ≤ r → 0 ≤ Ignition.line b U x r 0 := by rw [Ignition.clock]; exact id
  have hn (r : ℝ) : r ≤ 0 → Ignition.line b U x r 0 ≤ 0 := by rw [Ignition.clock]; exact id
  rcases lt_trichotomy 0 t with ht|ht|ht
  · rw [splice_right _ _ (hp _ ht.le)]
    exact (hw t).congr_of_eventuallyEq
      ((eventually_gt_nhds ht).mono fun s hs => splice_right _ _ (hp s hs.le))
  · subst t
    rw [← hasDerivWithinAt_univ,← Iic_union_Ici (a := (0:ℝ))]
    apply HasDerivWithinAt.union
    · rw [splice_left g (hn 0 le_rfl)]
      exact (hv _).hasDerivWithinAt.congr (fun s hs => splice_left h (hn s hs))
        (splice_left h (hn 0 le_rfl))
    · rw [splice_right _ _ (hp 0 le_rfl)]
      exact (hw _).hasDerivWithinAt.congr (fun s hs => splice_right _ _ (hp s hs))
        (splice_right _ _ (hp 0 le_rfl))
  · rw [splice_left g (hn _ ht.le)]
    exact (hv t).congr_of_eventuallyEq
      ((eventually_lt_nhds ht).mono fun s hs => splice_left h (hn s hs.le))

theorem splice_solution (hf : ContinuousLaw F) (hg : ContinuousLaw G)
    (h : ∀ x, x 0 = 0 → F x = G x) (hw : WeakIVP b U F w) (hv : WeakIVP b U G v) :
    WeakIVP b U (splice F G) (splice w v) := by
  have e : ∀ x, x 0 = 0 → w x = v x :=
    fun x hx => (hw.2.1 _ hx).trans (hv.2.1 _ hx).symm
  have g : ∀ x, x 0 = 0 → applied b F w x = applied b G v x := by
    intro x hx
    rw [applied,applied,e _ hx,rhs,rhs,h _ hx]
  refine (weak_iff (splice_law hf hg h)).mpr ⟨splice_cont hw.1 hv.1 e,
    fun x hx => (splice_right _ _ hx.ge).trans (hw.2.1 x hx),?_⟩
  intro x t
  rw [splice_applied]
  exact splice_derivative e g (((weak_iff hf).mp hw).2.2 x) (((weak_iff hg).mp hv).2.2 x) t

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

abbrev Delays := (Vec → ℝ) × (Vec → ℝ)

def Valid (d : Delays) := Canonical d.1 ∧ Canonical d.2

def both (b U Q : ℝ) (d : Delays) :=
  splice (Ignition.wait b U Q d.1) (Ignition.wait b U Q d.2)

theorem both_weak (b U Q : ℝ) {d : Delays} (h : Valid d) :
    WeakIVP b U (Trigger.law b U Q 0) (both b U Q d) := by
  have hf := Trigger.law_continuous b U Q 0
  have k := splice_solution hf hf (fun _ _ => rfl) (singular_exists b U Q h.1) (singular_exists b U Q h.2)
  rwa [show splice (Trigger.law b U Q 0) (Trigger.law b U Q 0) = Trigger.law b U Q 0 by
    funext x; simp only [splice,ite_self]] at k

theorem both_forward (b U Q : ℝ) (d : Delays) : Represents b U Q (both b U Q d) d.1 :=
  fun _ hx => splice_right _ _ hx

theorem both_backward (b U Q : ℝ) {d : Delays} (h : Valid d) :
    Represents b U Q (both b U Q d ∘ reverseTime b U) d.2 := by
  have e : ∀ z : X, z 0 = 0 → Ignition.wait b U Q d.1 z = Ignition.wait b U Q d.2 z :=
    fun _ hx => (hold_zero _ _ _ h.1 (.inl hx)).trans (hold_zero _ _ _ h.2 (.inl hx)).symm
  intro x hx
  rw [Function.comp_apply,both,splice_left e (by rw [reverse_clock]; exact neg_nonpos.mpr hx),
    reverse_wait]

theorem both_identified (b U Q : ℝ) {d e : Delays} (hd : Valid d) (he : Valid e)
    (h : both b U Q d = both b U Q e) : d = e := by
  have a := both_forward b U Q d
  have c := both_backward b U Q hd
  rw [h] at a c
  exact Prod.ext (read_unique a (fun y => (hd.1.delay y).2) (both_forward _ _ _ _)
    (fun y => (he.1.delay y).2)) (read_unique c (fun y => (hd.2.delay y).2)
    (both_backward _ _ _ he) (fun y => (he.2.delay y).2))

theorem both_complete (hw : WeakIVP b U (Trigger.law b U Q 0) w) :
    ∃! d : Delays, Valid d ∧ w = both b U Q d := by
  obtain ⟨f,⟨hf,ef⟩,_⟩ := singular_classification hw
  obtain ⟨g,⟨hg,eg⟩,_⟩ := singular_classification (reverse_weak hw)
  have hd : Valid (f,g) := ⟨hf,hg⟩
  have e : w = both b U Q (f,g) := by
    funext x
    rcases le_total 0 (x 0) with h|h
    · exact (ef x h).trans (both_forward _ _ _ (f,g) _ h).symm
    · have hr : 0 ≤ reverseTime b U x 0 := by rw [reverse_clock];exact neg_nonneg.mpr h
      have z := (eg _ hr).trans (both_backward b U Q hd _ hr).symm
      simpa only [Function.comp_apply,reverse_involution] using z
  exact ⟨(f,g),⟨hd,e⟩,fun d h => both_identified b U Q h.1 hd (h.2.symm.trans e)⟩

end Kasumi.Selection

end

#print axioms Kasumi.Selection.round_exists
#print axioms Kasumi.Selection.family_exists
#print axioms Kasumi.Selection.rounded_energy
#print axioms Kasumi.Selection.seed_majorant
#print axioms Kasumi.Selection.rounded_power
#print axioms Kasumi.Selection.weak_iff
#print axioms Kasumi.Selection.singular_classification
#print axioms Kasumi.Selection.singular_exists
#print axioms Kasumi.Selection.weak_unique
#print axioms Kasumi.Selection.selected_path
#print axioms Kasumi.Selection.selected_unique
#print axioms Kasumi.Selection.closed_weak
#print axioms Kasumi.Selection.reverse_cont
#print axioms Kasumi.Selection.reverse_clock
#print axioms Kasumi.Selection.reverse_line
#print axioms Kasumi.Selection.reverse_involution
#print axioms Kasumi.Selection.reverse_speed
#print axioms Kasumi.Selection.reverse_wait
#print axioms Kasumi.Selection.reverse_applied
#print axioms Kasumi.Selection.reverse_weak
#print axioms Kasumi.Selection.splice_right
#print axioms Kasumi.Selection.splice_left
#print axioms Kasumi.Selection.splice_cont
#print axioms Kasumi.Selection.splice_grad
#print axioms Kasumi.Selection.splice_c1
#print axioms Kasumi.Selection.initial_grad
#print axioms Kasumi.Selection.splice_law
#print axioms Kasumi.Selection.splice_applied
#print axioms Kasumi.Selection.splice_derivative
#print axioms Kasumi.Selection.splice_solution
#print axioms Kasumi.Selection.both_weak
#print axioms Kasumi.Selection.both_forward
#print axioms Kasumi.Selection.both_backward
#print axioms Kasumi.Selection.both_identified
#print axioms Kasumi.Selection.both_complete
