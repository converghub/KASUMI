import transport_components
import onset_bounds

/-! A transverse thermal corner with exact zero numerical residuals. -/
noncomputable section

namespace Kasumi.ThermalCrease
open Set Filter Topology Coupled General MeasureTheory
open ComponentControl Ignition.Piecewise TransportBound TransportPlateau

section ShapePart

variable {b U Q r : ℝ} {x : X} {p : Bool}

/-- Half-open numerical cells are disjoint. Their traces also see the plane. -/
def side (p : Bool) : Set X := if p then {x | 0 ≤ x 3} else {x | x 3 < 0}

theorem side_measurable (p : Bool) : MeasurableSet (side p) := by
  cases p
  · exact (isOpen_lt (continuous_apply 3 : Continuous (fun x : X => x 3))
      continuous_const).measurableSet
  exact (isClosed_le continuous_const (continuous_apply 3 : Continuous (fun x : X => x 3))).measurableSet

theorem side_cover (x : X) : ∃! p, x ∈ side p := by
  by_cases h : 0 ≤ x 3
  · refine ⟨true,h,?_⟩
    intro q hq
    cases q
    · exact (not_lt.mpr h hq).elim
    rfl
  refine ⟨false,lt_of_not_ge h,?_⟩
  intro q hq
  cases q
  · rfl
  exact (h hq).elim

def ordinate (p : Bool) (s : ℝ) := if p then s else -s

theorem side_agrees (hx : x ∈ side p) : ordinate p (x 3) = |x 3| := by
  cases p
  · exact (abs_of_neg (show x 3 < 0 from hx)).symm
  exact (abs_of_nonneg hx).symm

def delay (p : Bool) (y : Vec) := (1+ordinate p (y 2))^2/16

def panel (b U Q : ℝ) (p : Bool) := Ignition.wait b U Q (delay p)

def crease (b U Q : ℝ) := Ignition.wait b U Q (fun y => (1+|y 2|)^2/16)

theorem delay_c1 (p : Bool) : ContDiff ℝ 1 (delay p) := by
  have h : ContDiff ℝ 1 (fun y : Vec => y 2) := contDiff_apply ℝ ℝ 2
  cases p
  · exact ((contDiff_const.add h.neg).pow 2).div_const 16
  exact ((contDiff_const.add h).pow 2).div_const 16

theorem history (b U Q : ℝ) (p : Bool) : Ignition.History b U Q 0 (panel b U Q p) :=
  Ignition.waiting b U Q (delay_c1 p) (fun _ => div_nonneg (sq_nonneg _) (by norm_num))

theorem panel_agrees (b U Q : ℝ) (ha : ordinate p (x 3) = |x 3|) :
    panel b U Q p x = crease b U Q x := by
  unfold panel crease Ignition.wait delay
  rw [show Trigger.label b U Q x 2 = x 3 from rfl,ha]
  rfl

def cross (U Q : ℝ) (s : ℝ) := Trigger.terminal U Q + s • basis 3

theorem cross_zero (U Q : ℝ) : cross U Q 0 = Trigger.terminal U Q := by
  simp [cross]

theorem cross_vector (U Q s : ℝ) : cross U Q s = ![1,U-Q,0,s] := by
  funext i
  fin_cases i <;> simp only [cross,Pi.add_apply,Pi.smul_apply] <;>
    simp +decide [Trigger.terminal,basis,Pi.single_apply]

theorem cross_coord (U Q s : ℝ) : cross U Q s 3 = s := by
  rw [cross_vector]
  rfl

theorem cross_inside (b U Q : ℝ) {s : ℝ} (hs : |s| ≤ 1) : cross U Q s ∈ Trigger.tube b U Q := by
  rw [cross_vector]
  refine ⟨right_mem_Icc.mpr zero_le_one,fun i => ?_⟩
  fin_cases i <;> simp [Trigger.label,hs]

theorem cross_rate (U Q : ℝ) : HasDerivAt (cross U Q) (basis 3) 0 := by
  simpa only [one_smul] using
    (((hasDerivAt_id' (0:ℝ)).smul_const (basis 3)).const_add (Trigger.terminal U Q))

theorem crease_cont (b U Q : ℝ) : Continuous (crease b U Q) :=
  Evolve.start_smooth.continuous.comp ((Trigger.amp_c1 b U Q).continuous.sub
    (((continuous_const.add ((continuous_apply 2).comp
      (Trigger.label_c1 b U Q).continuous).abs).pow 2).div_const 16))

end ShapePart

section CornerPart

variable {b U Q r : ℝ} {x : X} {p : Bool}

theorem transverse_rates {g : ℝ → ℝ} {d : ℝ} (h₀ : g 0 = 1/8) (hg : HasDerivAt g d 0) :
    let f := fun s => Evolve.start (g s - (1+|s|)^2/16)
    HasDerivWithinAt f (d/8+1/64) (Icc (-1) 0) 0 ∧
    HasDerivWithinAt f (d/8-1/64) (Icc 0 1) 0 := by
  dsimp only
  have pos := (Evolve.start_rate _).comp 0
    (hg.sub ((((hasDerivAt_id' (0:ℝ)).const_add 1).pow 2).div_const 16))
  have neg := (Evolve.start_rate _).comp 0
    (hg.sub ((((hasDerivAt_id' (0:ℝ)).const_sub 1).pow 2).div_const 16))
  norm_num [h₀] at pos neg
  constructor
  · refine (neg.congr_deriv (by ring : _ = d/8+1/64)).hasDerivWithinAt.congr ?_ ?_
    · intro s hs
      simp only [Function.comp_apply,abs_of_nonpos hs.2,sub_eq_add_neg]
    simp
  refine (pos.congr_deriv (by ring : _ = d/8-1/64)).hasDerivWithinAt.congr ?_ ?_
  · intro s hs
    simp only [Function.comp_apply,abs_of_nonneg hs.1]
  simp

theorem crossing_rates (b U Q : ℝ) :
    ∃ d, HasDerivWithinAt (crease b U Q ∘ cross U Q) (d+1/64) (Icc (-1) 0) 0 ∧
      HasDerivWithinAt (crease b U Q ∘ cross U Q) (d-1/64) (Icc 0 1) 0 := by
  let g := Trigger.amp b U Q ∘ cross U Q
  have h₀ : g 0 = 1/8 := by
    simp only [g,Function.comp_apply,cross_zero]
    exact Trigger.amp_center b U Q rfl rfl rfl rfl
  have hg := ((Trigger.amp_c1 b U Q).differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt 0
    (cross_rate U Q)
  have hs : crease b U Q ∘ cross U Q =
      fun s => Evolve.start (g s - (1+|s|)^2/16) := by
    funext s
    simp only [Function.comp_apply,crease,Ignition.wait,
      show Trigger.label b U Q (cross U Q s) 2 = s from cross_coord U Q s]
    rfl
  rw [hs]
  exact ⟨_,transverse_rates h₀ hg⟩

theorem singular {w : Scalar} (e : ∀ s : ℝ, |s| ≤ 1 →
    w (cross U Q s) = crease b U Q (cross U Q s)) :
    ¬ DifferentiableAt ℝ w (Trigger.terminal U Q) := by
  intro hw
  rw [← cross_zero] at hw
  have h := hw.hasFDerivAt.comp_hasDerivAt 0 (cross_rate U Q)
  obtain ⟨d,hl,hr⟩ := crossing_rates b U Q
  have eq : (crease b U Q ∘ cross U Q) 0 = (w ∘ cross U Q) 0 :=
    (e _ (by norm_num : |(0:ℝ)| ≤ 1)).symm
  have a := (uniqueDiffOn_Icc (show (-1:ℝ) < 0 by norm_num) _ (right_mem_Icc.mpr (by norm_num))).eq_deriv _
    hl (h.hasDerivWithinAt.congr (fun _ ht => (e _
      (abs_le.mpr ⟨ht.1,ht.2.trans zero_le_one⟩)).symm) eq)
  have t := (uniqueDiffOn_Icc zero_lt_one _ (left_mem_Icc.mpr zero_le_one)).eq_deriv _
    hr (h.hasDerivWithinAt.congr (fun _ ht => (e _
      (abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans ht.1,ht.2⟩)).symm) eq)
  linarith only [a,t]

theorem no_smooth {w : Scalar} (e : EqOn w (crease b U Q) (Trigger.tube b U Q)) :
    ¬ DifferentiableAt ℝ w (Trigger.terminal U Q) :=
  singular (b:=b) fun _ hs => e (cross_inside b U Q hs)

end CornerPart

section CellsPart

variable {b U Q r : ℝ} {x : X} {p : Bool}

variable {D F I : Type*} [MeasurableSpace F] {g : Flow D F I} {l h : I} {c : D × Bool}

/-- Refinement for testing numerical fields. Surface traces are
inherited from the background. No variation formula on the new
cells is used in the volume audit. -/
def divide (g : Flow D F I) (u : Bool → Flow D F I) : Flow (D × Bool) F I where
  geo := {
    zone := g.geo.zone
    cell := fun c => g.geo.cell c.1 ∩ side c.2
    surface := g.geo.surface
    point := g.geo.point
    minus := fun y => (g.geo.minus y,decide (0 ≤ g.geo.point y 3))
    plus := fun y => (g.geo.plus y,decide (0 ≤ g.geo.point y 3))
    normal := g.geo.normal
    speed := g.geo.speed }
  field c := (u c.2).field c.1
  phase c := (u c.2).phase c.1
  transfer c := (u c.2).transfer c.1
  input c := (u c.2).input c.1
  entropy c := (u c.2).entropy c.1
  mode := g.mode

theorem divide_cover (e : ∀ᵐ x ∂volume.restrict g.geo.zone, ∃! d, x ∈ g.geo.cell d)
    (u : Bool → Flow D F I) :
    ∀ᵐ x ∂volume.restrict (divide g u).geo.zone, ∃! c, x ∈ (divide g u).geo.cell c := by
  filter_upwards [e] with x hx
  obtain ⟨d,hd,ha⟩ := hx
  obtain ⟨p,hp,hb⟩ := side_cover x
  exact ⟨(d,p),⟨hd,hp⟩,fun t ht => Prod.ext (ha t.1 ht.1) (hb t.2 ht.2)⟩

variable [DecidableEq I]

def layers (g : Flow D F I) (l h : I) (b U Q : ℝ) (p : Bool) :=
  diagonal g l h b U Q 0 0 (panel b U Q p)

def trial (g : Flow D F I) (l h : I) (b U Q : ℝ) :=
  divide g (layers g l h b U Q)

theorem trial_panel (a : Carrier.Pair g l h b U) (Q : ℝ) (c : D × Bool) (i : Bool) :
    progress b (trial g l h b U Q) l h c i = panel b U Q c.2 :=
  progress_diagonal a Q 0 0 (panel b U Q c.2) c.1 i

theorem trial_crease (a : Carrier.Pair g l h b U) (i : Bool)
    (hx : x ∈ region (trial g l h b U Q).geo c) :
    progress b (trial g l h b U Q) l h c i x = crease b U Q x := by
  rw [trial_panel a]
  refine upgrade (m:=(trial g l h b U Q).geo) (c:=c)
    (history _ _ _ _).smooth.continuous (crease_cont _ _ _) ?_ hx
  have t := ae_restrict_mem (μ:=(volume : Measure X)) (side_measurable c.2)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right t]
    with y hy using panel_agrees b U Q (side_agrees hy)

theorem trial_wall (a : Carrier.Pair g l h b U) (Q : ℝ) :
    FixedWall (trial g l h b U Q) l h b U Q := by
  intro c i x _ _ k
  rw [trial_panel a]
  exact (history _ _ _ _).wall x k

theorem trial_initial (a : Carrier.Pair g l h b U) (Q : ℝ) (c : D × Bool) (i : Bool)
    (hx : x 0 = 0) : progress b (trial g l h b U Q) l h c i x = 0 := by
  rw [trial_panel a]
  exact (history _ _ _ _).initial x hx

variable [Fintype D] [Fintype I]

theorem layers_checked (a : Carrier.Pair g l h b U) (s : Solution g)
    (sites : ∀ d, MeasurableSet (g.geo.cell d))
    (hz : Trigger.tube b U Q ⊆ g.geo.zone) (p : Bool) :
    Inputs g (layers g l h b U Q p) l h b U Q 0 0 0 := by
  have k := history b U Q p
  refine split_inputs a s sites hz le_rfl le_rfl k.smooth ?_
  refine (tube_rows a s k.smooth _ (input_cont _ _ _ _ k.smooth.continuous) hz).mpr ?_
  intro x _
  change |Carrier.rate b U (panel b U Q p) x - Ignition.source b U Q 0 (panel b U Q p) x| ≤ 0 + 0
  rw [k.balance x,sub_self,abs_zero,zero_add]

theorem trial_checked (a : Carrier.Pair g l h b U) (s : Solution g)
    (sites : ∀ d, MeasurableSet (g.geo.cell d))
    (hz : Trigger.tube b U Q ⊆ g.geo.zone) :
    Inputs g (trial g l h b U Q) l h b U Q 0 0 0 := by
  have k := layers_checked a s sites hz
  refine ⟨fun c => (sites c.1).inter (side_measurable c.2),hz,divide_cover s.cover _,?_,?_,?_,?_⟩
  · intro c i
    rw [trial_panel a]
    exact (history _ _ _ _).smooth
  · intro c d i x _ hc hd
    rw [trial_crease a i (on_cut hc),trial_crease a i (on_cut hd)]
  · intro c
    exact ae_restrict_of_ae_restrict_of_subset inter_subset_left ((k c.2).rows c.1)
  intro c
  exact ae_restrict_of_ae_restrict_of_subset inter_subset_left ((k c.2).costs c.1)

end CellsPart

section ExcludePart

variable {b U Q r : ℝ} {x : X} {p : Bool}

variable {D F I : Type*} [MeasurableSpace F] {g : Flow D F I} {l h : I} {c : D × Bool}

variable [DecidableEq I] [Fintype D] [Fintype I]

theorem no_extension (a : Carrier.Pair g l h b U)
    (k : Inputs g (trial g l h b U Q) l h b U Q 0 0 0) (i : Bool)
    {w : Scalar} (hw : DifferentiableAt ℝ w (Trigger.terminal U Q)) :
    ¬ ∀ c x, x ∈ Trigger.tube b U Q →
      x ∈ region (cut (trial g l h b U Q).geo (Trigger.tube b U Q)) c →
      progress b (trial g l h b U Q) l h c i x = w x := by
  intro e
  refine no_smooth (b:=b) ?_ hw
  intro x hx
  obtain ⟨c,hc⟩ := cut_fill k.sites k.zone k.cover hx
  exact (e c x hx hc).symm.trans (trial_crease a i (on_cut hc))

omit [DecidableEq I] in
theorem example_pair (a : Carrier.Pair g l h b U) (s : Solution g)
    (sites : ∀ d, MeasurableSet (g.geo.cell d))
    (hz : Trigger.tube b U Q ⊆ g.geo.zone) :
    ∃ z : Flow (D × Bool) F I, Inputs g z l h b U Q 0 0 0 ∧ FixedWall z l h b U Q ∧
    (∀ c i x, x 0 = 0 → progress b z l h c i x = 0) ∧
    ¬ ∃ w : Scalar, ContDiff ℝ 1 w ∧ ∀ c i x, x ∈ Trigger.tube b U Q →
      x ∈ region (cut z.geo (Trigger.tube b U Q)) c → progress b z l h c i x = w x := by
  classical
  have k := trial_checked a s sites hz
  refine ⟨_,k,trial_wall a Q,fun c i _ h₀ => trial_initial a Q c i h₀,?_⟩
  rintro ⟨w,hw,e⟩
  exact no_extension a k false (hw.differentiable le_rfl _) (fun c => e c false)

variable {y : Flow D F I} {d : D}

omit [DecidableEq I] in
theorem physical_smooth (a : Carrier.Pair g l h b U) (f : Free g y l h b U Q 0)
    (d : D) (i : Bool) : ContDiff ℝ 1 (progress b y l h d i) := by
  cases i
  · exact offset_smooth a f (.inl rfl) d
  exact contDiff_const.sub (offset_smooth a f (.inr rfl) d)

omit [Fintype D] [Fintype I] in
theorem identify (a : Carrier.Pair g l h b U) (i : Bool)
    (hx : x ∈ region (trial g l h b U Q).geo c)
    (e : ((trial g l h b U Q).field c (index l h i)).e x = (y.field d (index l h i)).e x) :
    progress b y l h d i x = crease b U Q x := by
  rw [← trial_crease a i hx]
  cases i
  · change ((trial g l h b U Q).field c l).e x = (y.field d l).e x at e
    simp [progress,Ignition.Piecewise.offset,e]
  change ((trial g l h b U Q).field c h).e x = (y.field d h).e x at e
  simp [progress,Ignition.Piecewise.offset,e]

theorem no_identical (a : Carrier.Pair g l h b U)
    (k : Inputs g (trial g l h b U Q) l h b U Q 0 0 0)
    (f : Free g y l h b U Q 0) (i : Bool)
    (live : ∀ s : ℝ, |s| ≤ 1 → cross U Q s ∈ region (cut g.geo (Trigger.tube b U Q)) d) :
    ¬ ∀ c x, x ∈ Trigger.tube b U Q →
      x ∈ region (cut (trial g l h b U Q).geo (Trigger.tube b U Q)) c →
      x ∈ region y.geo d →
      ((trial g l h b U Q).field c (index l h i)).e x = (y.field d (index l h i)).e x := by
  intro e
  refine singular (b:=b) (U:=U) (Q:=Q) ?_ ((physical_smooth a f d i).differentiable le_rfl _)
  intro s hs
  have t := cross_inside b U Q hs
  obtain ⟨c,hc⟩ := cut_fill k.sites k.zone k.cover t
  exact identify a i (on_cut hc) (e c _ t hc (by rw [f.geometry];exact on_cut (live s hs)))

theorem no_essential (a : Carrier.Pair g l h b U)
    (k : Inputs g (trial g l h b U Q) l h b U Q 0 0 0)
    (f : Free g y l h b U Q 0) (i : Bool)
    (live : ∀ s : ℝ, |s| ≤ 1 → cross U Q s ∈ region (cut g.geo (Trigger.tube b U Q)) d) :
    ¬ ∀ᵐ x ∂volume.restrict ((cut y.geo (Trigger.tube b U Q)).cell d),
      ∀ c, x ∈ (trial g l h b U Q).geo.cell c →
      ((trial g l h b U Q).field c (index l h i)).e x = (y.field d (index l h i)).e x := by
  intro e
  rw [f.geometry] at e
  have ht : ∀ᵐ x ∂volume, ∀ c, x ∈ (trial g l h b U Q).geo.cell c →
      x ∈ region (trial g l h b U Q).geo c :=
    ae_all_iff.mpr fun c => ae_imp_of_ae_restrict (typical _ c)
  have tk := ae_restrict_of_ae_restrict_of_subset
    (show (cut g.geo (Trigger.tube b U Q)).cell d ⊆ Trigger.tube b U Q from inter_subset_right)
    (ae_restrict_of_ae_restrict_of_subset k.zone k.cover)
  have h : EqOn (progress b y l h d i) (crease b U Q) (region (cut g.geo (Trigger.tube b U Q)) d) := by
    refine upgrade (physical_smooth a f d i).continuous (crease_cont _ _ _) ?_
    filter_upwards [e,tk,ae_restrict_of_ae ht] with x ex tx hx
    obtain ⟨c,hc⟩ := tx.exists
    exact identify a i (hx c hc) (ex c hc)
  exact singular (b:=b) (fun s hs => h (live s hs)) ((physical_smooth a f d i).differentiable le_rfl _)

end ExcludePart

section SupportPart

open General.Axial Onset

variable (q : Shock.Strength) (M Y Z b a : ℝ)

theorem cross_seen (d : Bool) {t : ℝ} (ht : |t| ≤ 1) :
    cross M q.Q t ∈ closure (flank q M Y Z b a d) := by
  let f := fun r : ℝ => cross (M+MovingGraph.sideSign d*r) q.Q t
  have fc : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp +decide [f,cross_vector] <;> fun_prop
  have hz : (0:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  have h := image_closure_subset_closure_image fc (mem_image_of_mem f hz)
  rw [show cross M q.Q t = f 0 by simp [f]]
  refine closure_minimal (t := closure (flank q M Y Z b a d)) ?_ isClosed_closure h
  rintro x ⟨r,hr,rfl⟩
  have ht' : f r ∈ Trigger.tube b M q.Q := by
    constructor
    · simp +decide [f,cross_vector]
    intro i
    have e : M+MovingGraph.sideSign d*r-q.Q - M+q.Q = MovingGraph.sideSign d*r := by ring
    fin_cases i <;> simp +decide [f,cross_vector,Trigger.label,e,ht]
    rw [abs_mul,abs_of_pos hr.1]
    cases d <;> simp [MovingGraph.sideSign,hr.2.le]
  have hc : f r ∈ (background q M Y Z b a).geo.cell d := by
    change 0 < MovingGraph.sideSign d * (f r 1 - (M-q.Q) * f r 0)
    cases d <;> simp +decide [f,cross_vector,MovingGraph.sideSign] <;>
      linarith only [hr.1]
  have ho : IsOpen ((background q M Y Z b a).geo.cell d) :=
    MovingGraph.cells_open (Shock.plane (M-q.Q)) d
  apply mem_closure_iff.mpr
  intro s hs hx
  obtain ⟨x,⟨h₁,h₂⟩,h₃⟩ := mem_closure_iff.mp (Trigger.tube_dense b M q.Q ht')
    _ (hs.inter ho) ⟨hx,hc⟩
  exact ⟨x,h₁,h₃,h₂⟩

theorem cross_live (d : Bool) (t : ℝ) (ht : |t| ≤ 1) :
    cross M q.Q t ∈ region (cut (background q M Y Z b a).geo (Trigger.tube b M q.Q)) d := by
  intro r hr
  have h := mem_closure_iff.mp (cross_seen q M Y Z b a d ht)
    _ Metric.isOpen_ball (Metric.mem_ball_self hr)
  apply lt_of_lt_of_le ((Metric.isOpen_ball.inter (open_flank q M Y Z b a d)).measure_pos volume h)
  exact measure_mono fun _ hx => ⟨⟨hx.2.2,interior_subset hx.2.1⟩,hx.1⟩

end SupportPart

section ShockPart

open General.Axial Onset

variable (q : Shock.Strength) (M Y Z : ℝ) {b a : ℝ}

abbrev Refined := Flow (Bool × Bool) Vec Species

/-- The extra numerical face is transverse to the moving shock. For
each side of the shock, even matching one member of the pair up to
a null set is impossible. -/
theorem front_failure (hb : 0 ≤ b) (ha : 0 ≤ a) :
    let g := background q M Y Z b a
    let W := Trigger.tube b M q.Q
    ∃ z : Refined, Inputs g z liquid solid b M q.Q 0 0 0 ∧
      FixedWall z liquid solid b M q.Q ∧
      (∀ c i x, x 0 = 0 → progress b z liquid solid c i x = 0) ∧
      ∀ y, Free g y liquid solid b M q.Q 0 → ∀ d i,
        (¬ ∀ c x, x ∈ W → x ∈ region (cut z.geo W) c → x ∈ region y.geo d →
          (z.field c (index liquid solid i)).e x = (y.field d (index liquid solid i)).e x) ∧
        (¬ ∀ᵐ x ∂volume.restrict ((cut y.geo W).cell d), ∀ c, x ∈ z.geo.cell c →
          (z.field c (index liquid solid i)).e x = (y.field d (index liquid solid i)).e x) := by
  have a₀ := pair q M Y Z b a
  have k := trial_checked a₀ (solution q M Y Z hb ha) (Onset.measurable q M Y Z b a)
    (show Trigger.tube b M q.Q ⊆ (background q M Y Z b a).geo.zone from subset_univ _)
  refine ⟨_,k,trial_wall a₀ q.Q,fun c i _ h₀ => trial_initial a₀ q.Q c i h₀,?_⟩
  intro y f d i
  have h := cross_live q M Y Z b a d
  exact ⟨no_identical a₀ k f i h,no_essential a₀ k f i h⟩

theorem liquid_obstruction (hb : 0 ≤ b) (ha : 0 ≤ a) :
    let g := background q M Y Z b a
    let W := Trigger.tube b M q.Q
    ∃ z : Refined, Inputs g z liquid solid b M q.Q 0 0 0 ∧
      FixedWall z liquid solid b M q.Q ∧
      (∀ c i x, x 0 = 0 → progress b z liquid solid c i x = 0) ∧
      ∀ y, Free g y liquid solid b M q.Q 0 →
        ¬ ∀ c d x, x ∈ W → x ∈ region (cut z.geo W) c → x ∈ region y.geo d →
          (z.field c liquid).e x = (y.field d liquid).e x := by
  obtain ⟨z,k,w,j,f⟩ := front_failure q M Y Z hb ha
  exact ⟨z,k,w,j,fun y h e => (f y h false false).1 (fun c => e c false)⟩

end ShockPart

end Kasumi.ThermalCrease

end

#print axioms Kasumi.ThermalCrease.side_measurable
#print axioms Kasumi.ThermalCrease.side_cover
#print axioms Kasumi.ThermalCrease.side_agrees
#print axioms Kasumi.ThermalCrease.delay_c1
#print axioms Kasumi.ThermalCrease.history
#print axioms Kasumi.ThermalCrease.panel_agrees
#print axioms Kasumi.ThermalCrease.cross_zero
#print axioms Kasumi.ThermalCrease.cross_vector
#print axioms Kasumi.ThermalCrease.cross_coord
#print axioms Kasumi.ThermalCrease.cross_inside
#print axioms Kasumi.ThermalCrease.cross_rate
#print axioms Kasumi.ThermalCrease.crease_cont
#print axioms Kasumi.ThermalCrease.transverse_rates
#print axioms Kasumi.ThermalCrease.crossing_rates
#print axioms Kasumi.ThermalCrease.singular
#print axioms Kasumi.ThermalCrease.no_smooth
#print axioms Kasumi.ThermalCrease.divide_cover
#print axioms Kasumi.ThermalCrease.trial_panel
#print axioms Kasumi.ThermalCrease.trial_crease
#print axioms Kasumi.ThermalCrease.trial_wall
#print axioms Kasumi.ThermalCrease.trial_initial
#print axioms Kasumi.ThermalCrease.layers_checked
#print axioms Kasumi.ThermalCrease.trial_checked
#print axioms Kasumi.ThermalCrease.no_extension
#print axioms Kasumi.ThermalCrease.example_pair
#print axioms Kasumi.ThermalCrease.physical_smooth
#print axioms Kasumi.ThermalCrease.identify
#print axioms Kasumi.ThermalCrease.no_identical
#print axioms Kasumi.ThermalCrease.no_essential
#print axioms Kasumi.ThermalCrease.cross_seen
#print axioms Kasumi.ThermalCrease.cross_live
#print axioms Kasumi.ThermalCrease.front_failure
#print axioms Kasumi.ThermalCrease.liquid_obstruction
