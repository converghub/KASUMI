import selection_law
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! The complete forward trace on the singular shear. Continuous
material delays are recovered uniformly at large time. Two exact
metric identities and stability under locally uniform convergence. -/
noncomputable section

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

def position (b U Q t : ℝ) (y : Vec) : X := ![t,y 0+(U+b*y 1)*t-Q,y 1,y 2]
def capacity (y : Vec) : ℝ := 1/4*∏ i, Trigger.gate (y i)

theorem site_label (b U Q t : ℝ) (y : Vec) :
    Trigger.label b U Q (position b U Q t y) = y := by
  funext i
  fin_cases i <;> simp [position,Trigger.label]
  ring

theorem site_time (b U Q t : ℝ) (y : Vec) : position b U Q t y 0 = t := rfl

theorem position_c1 (b U Q t : ℝ) : ContDiff ℝ 1 (position b U Q t) := by
  apply contDiff_pi.mpr
  intro i
  have d (j : Axis) : ContDiff ℝ 1 (fun y : Vec => y j) := contDiff_apply ℝ ℝ j
  fin_cases i
  · exact contDiff_const
  · exact ((d 0).add (((contDiff_const.add (contDiff_const.mul (d 1))).mul
      contDiff_const))).sub contDiff_const
  · exact d 1
  · exact d 2

theorem site_line (b U Q t : ℝ) (x : X) :
    position b U Q t (Trigger.label b U Q x) = Ignition.line b U x t := by
  funext i
  fin_cases i <;> simp +decide [position,Trigger.label,Ignition.line,Trigger.tangent,basis,Pi.single_apply]
  ring

theorem line_site (b U Q s t : ℝ) (y : Vec) :
    Ignition.line b U (position b U Q s y) t = position b U Q t y := by
  rw [← site_line b U Q,site_label]

theorem site_capacity (b U Q t : ℝ) (y : Vec) :
    Trigger.beta b U Q (position b U Q t y) = capacity y := by
  rw [Trigger.beta,site_label]
  rfl

theorem capacity_c1 : ContDiff ℝ 1 capacity := by
  have e : capacity = Trigger.beta 0 0 0 ∘ position 0 0 0 0 :=
    funext fun y => (site_capacity _ _ _ _ y).symm
  rw [e]
  exact (Trigger.beta_c1 _ _ _).comp (position_c1 _ _ _ _)

theorem capacity_range (y : Vec) : capacity y ∈ Icc (0:ℝ) (1/4) := by
  rw [← site_capacity 0 0 0 0 y]
  exact Trigger.beta_bounds _ _ _ _

theorem unused (b U Q t : ℝ) (y : Vec) :
    capacity y - Trigger.amp b U Q (position b U Q t y) =
      capacity y / (1+t^2) := by
  rw [Trigger.amp,site_time,site_capacity]
  field_simp
  ring

theorem capacity_upper (b U Q : ℝ) (x : X) :
    Trigger.amp b U Q x ≤ capacity (Trigger.label b U Q x) := by
  have e := (unused b U Q (x 0) (Trigger.label b U Q x)).ge
  rw [site_line,Ignition.here] at e
  exact sub_nonneg.mp ((div_nonneg (capacity_range _).1 (by positivity)).trans e)

def tail (t : ℝ) := (1:ℝ)/4/(1+t^2)

theorem tail_limit : Tendsto tail atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide : 2 ≠ 0)))

theorem gap (b U Q t : ℝ) (y : Vec) :
    capacity y - Trigger.amp b U Q (position b U Q t y) ∈ Icc (0:ℝ) (tail t) := by
  rw [unused]
  exact ⟨div_nonneg (capacity_range _).1 (by positivity),
    div_le_div_of_nonneg_right (capacity_range _).2 (by positivity)⟩

structure Canonical (θ : Vec → ℝ) : Prop where
  continuous : Continuous θ
  delay : ∀ y, θ y ∈ Icc (0:ℝ) (capacity y)

theorem cap_delay (h : Canonical θ) (y : Vec) : θ y ∈ Icc (0:ℝ) (1/4) :=
  ⟨(h.delay y).1,(h.delay y).2.trans (capacity_range _).2⟩

def observe (b U Q t : ℝ) (w : Scalar) (y : Vec) :=
  capacity y - Real.sqrt (w (position b U Q t y))

theorem observe_cont (b U Q t : ℝ) (h : Continuous w) :
    Continuous (observe b U Q t w) :=
  capacity_c1.continuous.sub (h.comp (position_c1 _ _ _ _).continuous).sqrt

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

def Represents (b U Q : ℝ) (w : Scalar) (θ : Vec → ℝ) :=
  ∀ x : X, 0 ≤ x 0 → w x = Ignition.wait b U Q θ x

def Tracks (b U Q : ℝ) (w : Scalar) :=
  Continuous w ∧ ∀ x, Ignition.Branch 0 (fun t => Trigger.amp b U Q (Ignition.line b U x t))
    (fun t => Trigger.speed b U Q (Ignition.line b U x t)) (fun t => w (Ignition.line b U x t))

theorem at_site (h : Represents b U Q w θ) (y : Vec) (ht : 0 ≤ t) :
    w (position b U Q t y) = (max (Trigger.amp b U Q (position b U Q t y) - θ y) 0)^2 := by
  rw [h _ ht,Ignition.wait,site_label]
  rfl

theorem observation_bound (h : Represents b U Q w θ) (hc : ∀ y, θ y ≤ capacity y)
    (ht : 0 ≤ t) (y : Vec) : observe b U Q t w y - θ y ∈ Icc (0:ℝ) (tail t) := by
  rw [observe,at_site h y ht,Real.sqrt_sq (le_max_right _ _)]
  obtain ⟨hl,hu⟩ := gap b U Q t y
  rcases le_total (Trigger.amp b U Q (position b U Q t y)-θ y) 0 with hv|hv
  · rw [max_eq_right hv]
    exact ⟨by linarith only [hc y],by linarith only [hv,hu]⟩
  · rw [max_eq_left hv]
    exact ⟨by linarith only [hl],by linarith only [hu]⟩

theorem readout (h : Represents b U Q w θ) (hc : ∀ y, θ y ≤ capacity y) :
    TendstoUniformly (fun t => observe b U Q t w) θ atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  filter_upwards [tail_limit.eventually (gt_mem_nhds he),eventually_ge_atTop 0] with t ht hu
  intro y
  obtain ⟨hl,hv⟩ := observation_bound h hc hu y
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg hl]
  exact hv.trans_lt ht

theorem read_unique (h : Represents b U Q w θ) (hc : ∀ y, θ y ≤ capacity y)
    (e : Represents b U Q w η) (hd : ∀ y, η y ≤ capacity y) :
    θ = η :=
  funext fun y => tendsto_nhds_unique ((readout h hc).tendsto_at y) ((readout e hd).tendsto_at y)

theorem track_site (h : Tracks b U Q w) (y : Vec) :
    ∃ d ∈ Icc (0:ℝ) (capacity y), ∀ t ≥ 0,
      w (position b U Q t y) = Evolve.start (Trigger.amp b U Q (position b U Q t y)-d) := by
  obtain ⟨d,hd,hist⟩ := Ignition.classify (h.2 (position b U Q 0 y))
  refine ⟨min d (capacity y),⟨le_min hd.1 (capacity_range y).1,min_le_right _ _⟩,fun t ht => ?_⟩
  have e := hist t ht
  rw [line_site] at e
  rw [e]
  rcases le_total d (capacity y) with h₀|h₀
  · rw [min_eq_left h₀]
  · have u := sub_nonneg.mp (gap b U Q t y).1
    unfold Evolve.start
    rw [min_eq_right h₀,max_eq_right (sub_nonpos.mpr (u.trans h₀)),max_eq_right (sub_nonpos.mpr u)]

theorem classify (h : Tracks b U Q w) :
    ∃! θ, Canonical θ ∧ Represents b U Q w θ := by
  choose θ hc he using track_site h
  have eq : Represents b U Q w θ := by
    intro x hx
    have f := he (Trigger.label b U Q x) (x 0) hx
    rwa [site_line,Ignition.here] at f
  have ht := fun y => (hc y).2
  refine ⟨θ,⟨⟨?_,hc⟩,eq⟩,fun η a => read_unique a.2 (fun y => (a.1.delay y).2) eq ht⟩
  exact (readout eq ht).continuous (.of_forall fun _ => observe_cont _ _ _ _ h.1)

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

theorem hold_zero (b U Q : ℝ) (h : Canonical θ) (hx : x 0 = 0 ∨ Trigger.wall b U Q x) :
    Ignition.wait b U Q θ x = 0 := Ignition.wait_zero (fun y => (h.delay y).1) hx

theorem hold_cont (b U Q : ℝ) (h : Canonical θ) :
    Continuous (Ignition.wait b U Q θ) :=
  Evolve.start_smooth.continuous.comp ((Trigger.amp_c1 b U Q).continuous.sub
    (h.continuous.comp (Trigger.label_c1 b U Q).continuous))

theorem hold_bounds (b U Q : ℝ) (h : Canonical θ) (x : X) :
    Ignition.wait b U Q θ x ∈ Icc (0:ℝ) (1/16) := by
  have hz := (h.delay (Trigger.label b U Q x)).1
  have e := Trigger.amp_bounds b U Q x
  have hu : max (Trigger.amp b U Q x - θ (Trigger.label b U Q x)) 0 ≤ 1/4 :=
    max_le ((sub_le_self _ hz).trans e.2) (by norm_num)
  refine ⟨sq_nonneg _,?_⟩
  exact (pow_le_pow_left₀ (le_max_right _ _) hu 2).trans (by norm_num)

theorem wait_root (b U Q : ℝ) (θ : Vec → ℝ) (x : X) :
    Real.sqrt (Ignition.wait b U Q θ x) =
      max (Trigger.amp b U Q x - θ (Trigger.label b U Q x)) 0 :=
  Real.sqrt_sq (le_max_right _ _)

theorem wait_power (b U Q : ℝ) (h : Canonical θ) (x : X) :
    Ignition.source b U Q 0 (Ignition.wait b U Q θ) x =
      2*Trigger.speed b U Q x * max (Trigger.amp b U Q x - θ (Trigger.label b U Q x)) 0 := by
  have e := hold_bounds b U Q h x
  rw [Ignition.scalar,Ignition.current_eq _ _ e.1 (e.2.trans (by norm_num)),
    zero_pow (by decide : 2 ≠ 0),zero_add,wait_root]

theorem hold_derivative (b U Q : ℝ) (h : Canonical θ) (x : X) (t : ℝ) :
    HasDerivAt (fun s => Ignition.wait b U Q θ (Ignition.line b U x s))
      (Ignition.source b U Q 0 (Ignition.wait b U Q θ) (Ignition.line b U x t)) t := by
  rw [wait_power b U Q h]
  simp only [Ignition.wait,Ignition.keep]
  apply ((Evolve.start_rate _).comp t ((Ignition.clock_rate b U Q x t).sub_const
    (θ (Trigger.label b U Q x)))).congr_deriv
  ring

theorem hold_tracks (b U Q : ℝ) (h : Canonical θ) :
    Tracks b U Q (Ignition.wait b U Q θ) := by
  refine ⟨hold_cont _ _ _ h,fun x => ⟨Trigger.amp_trace _ _ _ (.inl (Ignition.clock _ _ _ _)),
    hold_zero _ _ _ h (.inl (Ignition.clock _ _ _ _)),fun _ _ => Trigger.amp_bounds _ _ _ _,
    fun s hs => Trigger.speed_nonneg _ _ _ (by rw [Ignition.clock];exact hs),
    fun _ _ => Ignition.clock_rate _ _ _ _ _,fun s _ => ?_⟩⟩
  have e := hold_derivative b U Q h x s
  rwa [Ignition.scalar] at e

theorem represent_self (b U Q : ℝ) (θ : Vec → ℝ) :
    Represents b U Q (Ignition.wait b U Q θ) θ := fun _ _ => rfl

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

theorem observation_limit (h : Represents b U Q w θ) (hc : Canonical θ) (y : Vec) :
    Tendsto (fun t => Real.sqrt (w (position b U Q t y))) atTop (𝓝 (capacity y - θ y)) := by
  simpa only [observe,sub_sub_cancel] using (tendsto_const_nhds (x := capacity y)).sub
    ((readout h (fun z => (hc.delay z).2)).tendsto_at y)

theorem root_metric (hw : Represents b U Q w θ) (hv : Represents b U Q v η)
    (hc : Canonical θ) (hd : Canonical η) :
    (∀ x : X, 0 ≤ x 0 → |Real.sqrt (w x)-Real.sqrt (v x)| ≤ r) ↔ ∀ y, |θ y-η y| ≤ r := by
  constructor
  · intro h y
    have lim := ((observation_limit hw hc y).sub (observation_limit hv hd y)).abs
    rw [sub_sub_sub_cancel_left,abs_sub_comm] at lim
    exact le_of_tendsto lim ((eventually_ge_atTop (0:ℝ)).mono fun t ht =>
      h (position b U Q t y) ht)
  · intro h x hx
    rw [hw _ hx,hv _ hx,wait_root,wait_root]
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    apply h

theorem hold_limit (h : Represents b U Q w θ) (hc : Canonical θ) (y : Vec) :
    Tendsto (fun t => w (position b U Q t y)) atTop (𝓝 ((capacity y-θ y)^2)) := by
  apply ((observation_limit h hc y).pow 2).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact Real.sq_sqrt (by
    rw [h _ (show 0 ≤ position b U Q t y 0 from ht)]
    exact (hold_bounds _ _ _ hc _).1)

theorem translate_squares {u z c a : ℝ} (hu : u ≤ c) (hz : z ≤ c) (ha : a ≤ c) :
    |(max (a-u) 0)^2-(max (a-z) 0)^2| ≤ |(c-u)^2-(c-z)^2| := by
  rw [sq_sub_sq,sq_sub_sq,abs_mul,abs_mul,
    abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)),
    abs_of_nonneg (add_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hz))]
  have hh : |max (a-u) 0 - max (a-z) 0| ≤ |c-u-(c-z)| := by
    simpa only [sub_sub_sub_cancel_left] using abs_max_sub_max_le_abs (a-u) (a-z) 0
  exact mul_le_mul (add_le_add
    (max_le (sub_le_sub ha le_rfl) (sub_nonneg.mpr hu))
    (max_le (sub_le_sub ha le_rfl) (sub_nonneg.mpr hz))) hh
    (abs_nonneg _) (add_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hz))

theorem field_metric (hw : Represents b U Q w θ) (hv : Represents b U Q v η)
    (hc : Canonical θ) (hd : Canonical η) :
    (∀ x : X, 0 ≤ x 0 → |w x-v x| ≤ r) ↔
    ∀ y, |(capacity y-θ y)^2-(capacity y-η y)^2| ≤ r := by
  constructor
  · intro h y
    have lim := ((hold_limit hw hc y).sub (hold_limit hv hd y)).abs
    exact le_of_tendsto lim ((eventually_ge_atTop (0:ℝ)).mono fun t ht =>
      h (position b U Q t y) ht)
  · intro h x hx
    rw [hw _ hx,hv _ hx]
    exact (translate_squares (hc.delay _).2 (hd.delay _).2 (capacity_upper b U Q x)).trans (h _)

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

abbrev Response := X → ℝ → ℝ → ℝ

def temps (b : ℝ) (x : X) (u : ℝ) :=
  (Ignition.base b x + u,Ignition.base b x + (1-u))

def rhs (b : ℝ) (F : Response) (x : X) (u : ℝ) :=
  F x (temps b x u).1 (temps b x u).2

def applied (b : ℝ) (F : Response) (w : Scalar) : Scalar := fun x => rhs b F x (w x)

def Init (w : Scalar) : Prop := ∀ x, x 0 = 0 → w x = 0

def Regular (F : Response) :=
  ∃ K : NNReal, ∀ x, LipschitzWith K (fun p : ℝ × ℝ => F x p.1 p.2)

def ContinuousLaw (F : Response) :=
  Continuous (fun z : X × ℝ × ℝ => F z.1 z.2.1 z.2.2)

def Characteristic (b U : ℝ) (F : Response) (w : Scalar) :=
  ∀ x t, HasDerivAt (fun s => w (Ignition.line b U x s))
    (applied b F w (Ignition.line b U x t)) t

variable {F G : Response}

theorem temp_isometry (b : ℝ) (x : X) : Isometry (temps b x) := by
  apply Isometry.of_dist_eq
  intro u v
  simp only [temps,Prod.dist_eq,Real.dist_eq,add_sub_add_left_eq_sub,sub_sub_sub_cancel_left,
    abs_sub_comm v u,max_self]

theorem applied_continuous (b : ℝ) (hf : ContinuousLaw F) (hw : Continuous w) :
    Continuous (applied b F w) := by
  have c : Continuous (Ignition.base b) :=
    continuous_const.add (continuous_const.mul (continuous_apply 0))
  exact hf.comp (continuous_id.prodMk ((c.add hw).prodMk (c.add
    ((continuous_const (y := (1:ℝ))).sub hw))))

theorem rhs_lipschitz (b : ℝ) (h : Regular F) :
    ∃ K : NNReal, ∀ x, LipschitzWith K (rhs b F x) := by
  obtain ⟨K,hK⟩ := h
  refine ⟨K,fun x => ?_⟩
  have e := (hK x).comp (temp_isometry b x).lipschitz
  rw [mul_one] at e
  exact e

theorem characteristic_unique (hf : Regular F) (h : Characteristic b U F w)
    (k : Characteristic b U F v) (i : ∀ x, x 0 = 0 → w x = v x) : w = v := by
  obtain ⟨K,hK⟩ := rhs_lipschitz b hf
  funext x
  have e := ODE_solution_unique_univ (s := fun _ => univ) (t₀ := 0)
    (v := fun t => rhs b F (Ignition.line b U x t))
    (f := fun t => w (Ignition.line b U x t)) (g := fun t => v (Ignition.line b U x t))
    (fun _ => (hK _).lipschitzOnWith) (fun t => ⟨h x t,trivial⟩)
    (fun t => ⟨k x t,trivial⟩) (i _ (Ignition.clock _ _ _ _))
  simpa only [Ignition.here] using congrFun e (x 0)

theorem singular_tracks (h : Characteristic b U (Trigger.law b U Q 0) w)
    (hw : Continuous w) (hi : Init w) : Tracks b U Q w := by
  refine ⟨hw,fun x => ⟨Trigger.amp_trace _ _ _ (.inl (Ignition.clock _ _ _ _)),
    hi _ (Ignition.clock _ _ _ _), fun _ _ => Trigger.amp_bounds _ _ _ _,
    fun _ hs => Trigger.speed_nonneg _ _ _ (by rw [Ignition.clock];exact hs),
    fun _ _ => Ignition.clock_rate _ _ _ _ _,fun s _ => ?_⟩⟩
  have de : HasDerivAt (fun t => w (Ignition.line b U x t))
      (Ignition.source b U Q 0 w (Ignition.line b U x s)) s := h x s
  rwa [Ignition.scalar] at de

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

def Range (θ : Vec → ℝ) := ∀ y, θ y ∈ Icc (0:ℝ) (1/4)

theorem path_cont (b U Q : ℝ) (hd : 0 < δ) (hr : Range θ) (ht : Continuous θ) :
    Continuous (path b U Q δ θ) := by
  have j := (ht.comp (Trigger.label_c1 b U Q).continuous).prodMk
    (Trigger.amp_c1 b U Q).continuous
  rw [continuous_iff_continuousAt]
  intro x
  exact (state_c1 hd (hr (Trigger.label b U Q x)).1 (Trigger.amp_bounds b U Q x).1
    ).continuousAt.comp (x := x) j.continuousAt

theorem path_init (b U Q : ℝ) (hd : 0 < δ) (hr : Range θ) :
    Init (path b U Q δ θ) :=
  fun _ hx => path_trace b U Q hd (fun y => (hr y).1) (.inl hx)

theorem regular (b U Q : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/8) (hr : Range θ) :
    Regular (law b U Q δ θ) :=
  ⟨_,law_lipschitz b U Q hd hu (fun y => (hr y).1)⟩

theorem path_characteristic (b U Q : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/8) (hr : Range θ) :
    Characteristic b U (law b U Q δ θ) (path b U Q δ θ) := by
  intro x t
  change HasDerivAt _ (source b U Q δ θ (path b U Q δ θ) (Ignition.line b U x t)) _
  rw [path_source b U Q hd hu (fun y => (hr y).1)]
  simp only [path,Ignition.keep]
  apply ((state_deriv hd (hr (Trigger.label b U Q x)).1
    (Trigger.amp_bounds b U Q (Ignition.line b U x t)).1).comp t
      (Ignition.clock_rate b U Q x t)).congr_deriv
  ring

theorem path_unique (hd : 0 < δ) (hu : δ ≤ 1/8) (hr : Range θ)
    (hi : Init w) (hw : Characteristic b U (law b U Q δ θ) w) :
    w = path b U Q δ θ :=
  characteristic_unique (regular b U Q hd hu hr) hw (path_characteristic b U Q hd hu hr)
    fun x hx => (hi x hx).trans (path_init b U Q hd hr x hx).symm

theorem path_only (b U Q : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/8) (hr : Range θ) :
    ∃! w, Init w ∧ Characteristic b U (law b U Q δ θ) w :=
  ⟨_,⟨path_init b U Q hd hr,path_characteristic b U Q hd hu hr⟩,
    fun _ h => path_unique hd hu hr h.1 h.2⟩

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

variable {α ι : Type*} [TopologicalSpace α] {p : Filter ι} {A : ι → α → ℝ} {f : α → ℝ}

theorem diagonal_convergence (hl : TendstoLocallyUniformly A f p) (hc : Continuous f)
    (z : α) : Tendsto (fun y : ι × α => A y.1 y.2) (p ×ˢ 𝓝 z) (𝓝 (f z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h := Metric.tendstoUniformlyOnFilter_iff.mp
    (tendstoLocallyUniformly_iff_filter.mp hl z) (ε/2) (half_pos he)
  have h₂ : Tendsto (fun y : ι × α => f y.2) (p ×ˢ 𝓝 z) (𝓝 (f z)) :=
    (hc.tendsto z).comp tendsto_snd
  filter_upwards [h,Metric.tendsto_nhds.mp h₂ (ε/2) (half_pos he)] with y hv hw
  rw [dist_comm] at hv
  exact lt_of_le_of_lt (dist_triangle _ (f y.2) _) (by simpa using add_lt_add hv hw)

theorem convergence_diagonal (hc : Continuous f)
    (h : ∀ z, Tendsto (fun y : ι × α => A y.1 y.2) (p ×ˢ 𝓝 z) (𝓝 (f z))) :
    TendstoLocallyUniformly A f p := by
  rw [tendstoLocallyUniformly_iff_filter]
  intro z
  rw [Metric.tendstoUniformlyOnFilter_iff]
  intro ε he
  have h₂ : Tendsto (fun y : ι × α => f y.2) (p ×ˢ 𝓝 z) (𝓝 (f z)) :=
    (hc.tendsto z).comp tendsto_snd
  have hl := h₂.dist (h z)
  rw [dist_self] at hl
  exact hl.eventually (gt_mem_nhds he)

def Flat (F : Response) (z : X × ℝ × ℝ) := F z.1 z.2.1 z.2.2

variable {W : ι → Scalar} {L : ι → Response} {F : Response}

theorem compose_local (b : ℝ)
    (hc : ContinuousLaw F) (h : TendstoLocallyUniformly (fun i => Flat (L i)) (Flat F) p)
    (hw : Continuous w) (k : TendstoLocallyUniformly W w p) :
    TendstoLocallyUniformly (fun i => applied b (L i) (W i)) (applied b F w) p := by
  apply convergence_diagonal (applied_continuous b hc hw)
  intro x
  have cb : Continuous (Ignition.base b) := continuous_const.add (continuous_const.mul
    (continuous_apply 0))
  have he : Tendsto (fun z : ι × X => Ignition.base b z.2) (p ×ˢ 𝓝 x) (𝓝 (Ignition.base b x)) :=
    (cb.tendsto x).comp tendsto_snd
  have hu := diagonal_convergence k hw x
  have hz := (tendsto_snd (f := p)).prodMk_nhds ((he.add hu).prodMk_nhds
    (he.add ((tendsto_const_nhds (x := (1:ℝ))).sub hu)))
  exact (diagonal_convergence h hc _).comp (tendsto_fst.prodMk hz)

end Kasumi.Selection

namespace Kasumi.Selection
open Set Filter Topology Coupled General MeasureTheory

variable {b U Q δ t s r : ℝ} {θ η : Vec → ℝ} {w v : Scalar} {x : X}

variable {ι : Type*} {p : Filter ι} {W S : ι → Scalar} {L : ι → Response} {F : Response}

theorem point_limit (h : TendstoLocallyUniformly W w p) (x : X) :
    Tendsto (fun i => W i x) p (𝓝 (w x)) :=
  (tendstoLocallyUniformlyOn_univ.mpr h).tendsto_at (mem_univ x)

theorem fixed_line_cont (b U : ℝ) (x : X) : Continuous (Ignition.line b U x) :=
  continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)

theorem source_limit [p.NeBot] {J : Scalar} (h : TendstoLocallyUniformly S J p)
    (k : ∀ x, Tendsto (fun i => W i x) p (𝓝 (w x)))
    (hd : ∀ᶠ i in p, ∀ x t, HasDerivAt (fun s => W i (Ignition.line b U x s))
      (S i (Ignition.line b U x t)) t) (x : X) (t : ℝ) :
    HasDerivAt (fun s => w (Ignition.line b U x s)) (J (Ignition.line b U x t)) t := by
  have hj := (tendstoLocallyUniformlyOn_univ.mpr (h.comp (Ignition.line b U x) (fixed_line_cont _ _ _)))
  exact hasDerivAt_of_tendstoLocallyUniformlyOn
    (f := fun i s => W i (Ignition.line b U x s)) (g := fun s => w (Ignition.line b U x s))
    isOpen_univ hj (hd.mono fun i hi t _ => hi x t) (fun _ _ => k _) (mem_univ t)

theorem initial_limit [p.NeBot] (h : TendstoLocallyUniformly W w p)
    (hi : ∀ᶠ i in p, Init (W i)) : Init w := by
  intro x hx
  exact tendsto_nhds_unique (point_limit h x) (tendsto_const_nhds.congr' (hi.mono
    fun _ hh => (hh x hx).symm))

theorem characteristic_closed [p.NeBot]
    (hc : ContinuousLaw F) (h : TendstoLocallyUniformly (fun i => Flat (L i)) (Flat F) p)
    (k : TendstoLocallyUniformly W w p)
    (he : ∀ᶠ i in p, Continuous (W i) ∧ Init (W i) ∧ Characteristic b U (L i) (W i)) :
    Continuous w ∧ Init w ∧ Characteristic b U F w := by
  have hw := k.continuous (he.mono fun _ hi => hi.1)
  exact ⟨hw,initial_limit k (he.mono fun _ hi => hi.2.1),
    source_limit (compose_local b hc h hw k) (point_limit k) (he.mono fun _ hi => hi.2.2)⟩

theorem limit_classification [p.NeBot]
    (h : TendstoLocallyUniformly (fun i => Flat (L i)) (Flat (Trigger.law b U Q 0)) p)
    (k : TendstoLocallyUniformly W w p)
    (he : ∀ᶠ i in p, Continuous (W i) ∧ Init (W i) ∧ Characteristic b U (L i) (W i)) :
    ∃! θ, Canonical θ ∧ Represents b U Q w θ := by
  obtain ⟨hw,hi,hj⟩ := characteristic_closed (Trigger.law_continuous _ _ _ _) h k he
  exact classify (singular_tracks hj hw hi)

end Kasumi.Selection

end

#print axioms Kasumi.Selection.site_label
#print axioms Kasumi.Selection.site_time
#print axioms Kasumi.Selection.position_c1
#print axioms Kasumi.Selection.site_line
#print axioms Kasumi.Selection.line_site
#print axioms Kasumi.Selection.site_capacity
#print axioms Kasumi.Selection.capacity_c1
#print axioms Kasumi.Selection.capacity_range
#print axioms Kasumi.Selection.unused
#print axioms Kasumi.Selection.capacity_upper
#print axioms Kasumi.Selection.tail_limit
#print axioms Kasumi.Selection.gap
#print axioms Kasumi.Selection.cap_delay
#print axioms Kasumi.Selection.observe_cont
#print axioms Kasumi.Selection.at_site
#print axioms Kasumi.Selection.observation_bound
#print axioms Kasumi.Selection.readout
#print axioms Kasumi.Selection.read_unique
#print axioms Kasumi.Selection.track_site
#print axioms Kasumi.Selection.classify
#print axioms Kasumi.Selection.hold_zero
#print axioms Kasumi.Selection.hold_cont
#print axioms Kasumi.Selection.hold_bounds
#print axioms Kasumi.Selection.wait_root
#print axioms Kasumi.Selection.wait_power
#print axioms Kasumi.Selection.hold_derivative
#print axioms Kasumi.Selection.hold_tracks
#print axioms Kasumi.Selection.represent_self
#print axioms Kasumi.Selection.observation_limit
#print axioms Kasumi.Selection.root_metric
#print axioms Kasumi.Selection.hold_limit
#print axioms Kasumi.Selection.translate_squares
#print axioms Kasumi.Selection.field_metric
#print axioms Kasumi.Selection.temp_isometry
#print axioms Kasumi.Selection.applied_continuous
#print axioms Kasumi.Selection.rhs_lipschitz
#print axioms Kasumi.Selection.characteristic_unique
#print axioms Kasumi.Selection.singular_tracks
#print axioms Kasumi.Selection.path_cont
#print axioms Kasumi.Selection.path_init
#print axioms Kasumi.Selection.regular
#print axioms Kasumi.Selection.path_characteristic
#print axioms Kasumi.Selection.path_unique
#print axioms Kasumi.Selection.path_only
#print axioms Kasumi.Selection.diagonal_convergence
#print axioms Kasumi.Selection.convergence_diagonal
#print axioms Kasumi.Selection.compose_local
#print axioms Kasumi.Selection.point_limit
#print axioms Kasumi.Selection.fixed_line_cont
#print axioms Kasumi.Selection.source_limit
#print axioms Kasumi.Selection.initial_limit
#print axioms Kasumi.Selection.characteristic_closed
#print axioms Kasumi.Selection.limit_classification
