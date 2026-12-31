import drive_field
import drive

/-! Exact pressure error on a three-dimensional rectangle at fixed time.

Two one-sided mismatch intervals and the common downstream interval
account for the whole p-th moment. The minimax statement allows arbitrary
measurable estimates of pressure. Its witness averages the two endpoint
profiles and need not itself be a member of the coupled family. -/

noncomputable section
namespace Kasumi.Drive
open Coupled General Set MeasureTheory Validation.Moving
open scoped ENNReal

/-- Both pressure traces belong to the actual coupled state. -/
theorem gas_pressure (M Y Z b a : ℝ) {x : ℝ} (hx : 1 < x) (c : Bool) (z : X) :
    ((field M Y Z b a x).field c Axial.gas).pressure z =
      if c then pressure x else 1/2 := by
  cases c
  · change 1 * (wave x).up = 1/2
    rw [one_mul, Shock.Strength.up_eq]
  · change (wave x).R * (wave x).down = pressure x
    rw [pressure_of_strength, wave_Q hx]

namespace Pressure

/-- Fourth entry of the gas tuple in the assembled Eulerian field. -/
def actual (M Y Z b a t x : ℝ) (z : Vec) : ℝ :=
  (eulerian (field M Y Z b a x) (slice t z) Axial.gas).2.2.2.1

def profile (s P : ℝ) (z : Vec) : ℝ := if s < z 0 then P else 1/2

theorem profile_measurable (s P : ℝ) : Measurable (profile s P) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply _))
    measurable_const measurable_const

theorem front_null (s : ℝ) : ∀ᵐ z : Vec ∂volume, z 0 ≠ s := by
  rw [ae_iff]
  simp only [not_not]
  apply Impact.Atlas.null_by_fibres (n := 2) 0
  · exact measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  · intro y
    simp only [mem_setOf_eq, Impact.Atlas.ins_self]
    exact countable_singleton _

theorem actual_value (M Y Z b a t : ℝ) {x : ℝ} (hx : 1 < x) {z : Vec}
    (hz : z 0 ≠ (M-x)*t) :
    actual M Y Z b a t x z = profile ((M-x)*t) (pressure x) z := by
  let f := field M Y Z b a x
  have hc (c : Bool) : slice t z ∈ f.geo.cell c ↔
      if c then (M-x)*t < z 0 else z 0 < (M-x)*t := by
    change 0 < MovingGraph.sideSign c * Impact.Atlas.level
      (Shock.plane (M - (wave x).Q)) (slice t z) ↔ _
    rw [Shock.level_eq, wave_Q hx]
    change 0 < MovingGraph.sideSign c * (z 0 - (M-x)*t) ↔ _
    cases c <;> simp [MovingGraph.sideSign, sub_pos, sub_neg]
  have he (c : Bool) (h : slice t z ∈ f.geo.cell c) :
      actual M Y Z b a t x z = if c then pressure x else 1/2 := by
    have hu : ∃! d, slice t z ∈ f.geo.cell d := by
      refine ⟨c,h,?_⟩
      intro d hd
      rw [hc] at h hd
      cases c <;> cases d <;> simp only [Bool.false_eq_true, if_false, if_true] at *
      all_goals first | rfl | linarith
    unfold actual eulerian
    rw [assemble_eq hu h]
    exact gas_pressure M Y Z b a hx c (slice t z)
  rcases lt_or_gt_of_ne hz with h|h
  · rw [profile, if_neg (not_lt.mpr h.le)]
    exact he false ((hc false).mpr h)
  · rw [profile, if_pos h]
    exact he true ((hc true).mpr h)

theorem actual_ae (M Y Z b a t : ℝ) {x : ℝ} (hx : 1 < x) :
    actual M Y Z b a t x =ᵐ[volume] profile ((M-x)*t) (pressure x) := by
  filter_upwards [front_null ((M-x)*t)] with z hz
  exact actual_value M Y Z b a t hx hz

/-- A fixed transverse rectangle. The axial interval is supplied separately. -/
structure Rect where
  y₀ : ℝ
  y₁ : ℝ
  z₀ : ℝ
  z₁ : ℝ
  hy : y₀ ≤ y₁
  hz : z₀ ≤ z₁

namespace Rect

variable (B : Rect)

def area := (B.y₁ - B.y₀) * (B.z₁ - B.z₀)

theorem area_nonneg : 0 ≤ B.area :=
  mul_nonneg (sub_nonneg.mpr B.hy) (sub_nonneg.mpr B.hz)

def box (l r : ℝ) : Set Vec :=
  univ.pi ![Ioc l r, Ioc B.y₀ B.y₁, Ioc B.z₀ B.z₁]

theorem box_iff {l r : ℝ} {z : Vec} :
    z ∈ B.box l r ↔ z 0 ∈ Ioc l r ∧ z 1 ∈ Ioc B.y₀ B.y₁ ∧ z 2 ∈ Ioc B.z₀ B.z₁ := by
  constructor
  · intro h
    exact ⟨h 0 trivial,h 1 trivial,h 2 trivial⟩
  · rintro ⟨h,i,j⟩ k _
    fin_cases k
    · exact h
    · exact i
    · exact j

theorem measurable (l r : ℝ) : MeasurableSet (B.box l r) := by
  apply MeasurableSet.pi (countable_univ)
  intro i _
  fin_cases i <;> exact measurableSet_Ioc

theorem volume_eq (l r : ℝ) :
    volume (B.box l r) = ENNReal.ofReal (r-l) * ENNReal.ofReal B.area := by
  rw [box, volume_pi_pi, Fin.prod_univ_three, area, ENNReal.ofReal_mul (sub_nonneg.mpr B.hy)]
  simp [Real.volume_Ioc, mul_assoc]

theorem finite (l r : ℝ) : volume (B.box l r) ≠ ⊤ := by
  rw [B.volume_eq]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

end Rect

def strip (s q : ℝ) : Set Vec := {z | s < z 0 ∧ z 0 ≤ q}
def downstream (s : ℝ) : Set Vec := {z | s < z 0}

theorem strip_measurable (s q : ℝ) : MeasurableSet (strip s q) :=
  (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
    (measurableSet_le (measurable_pi_apply _) measurable_const)

theorem downstream_measurable (s : ℝ) : MeasurableSet (downstream s) :=
  measurableSet_lt measurable_const (measurable_pi_apply _)

theorem strip_box (B : Rect) (l r s q : ℝ) :
    strip s q ∩ B.box l r = B.box (max l s) (min r q) := by
  ext z
  simp only [strip, mem_inter_iff, mem_setOf_eq, B.box_iff, mem_Ioc, max_lt_iff, le_min_iff]
  tauto

theorem downstream_box (B : Rect) (l r s : ℝ) :
    downstream s ∩ B.box l r = B.box (max l s) r := by
  ext z
  simp only [downstream, mem_inter_iff, mem_setOf_eq, B.box_iff, mem_Ioc, max_lt_iff]
  tauto

theorem disjoint_error {n : ℕ} (hn : 1 ≤ n) (s P q Q : ℝ) (z : Vec) :
    ENNReal.ofReal (dist (profile s P z) (profile q Q z)^n) =
      (strip s q).indicator (fun _ => ENNReal.ofReal (|P-1/2|^n)) z +
      ((strip q s).indicator (fun _ => ENNReal.ofReal (|Q-1/2|^n)) z +
      (downstream (max s q)).indicator (fun _ => ENNReal.ofReal (|P-Q|^n)) z) := by
  have h : n ≠ 0 := Nat.ne_of_gt hn
  by_cases hs : s < z 0 <;> by_cases hq : q < z 0 <;>
    simp [profile,strip,downstream,indicator,hs,hq,max_lt_iff,← not_lt,Real.dist_eq,h]
  rw [abs_sub_comm]

theorem clipped_real (x : ℝ) : ENNReal.ofReal (max 0 x) = ENNReal.ofReal x := by
  rcases le_total 0 x with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]

/-- The three terms correspond to the two possible mismatch directions
and the common downstream region. Reversed or empty intervals contribute zero. -/
def cost (B : Rect) (l r : ℝ) (n : ℕ) (s P q Q : ℝ) :=
  B.area * (|P-1/2|^n * max 0 (min r q - max l s) +
    (|Q-1/2|^n * max 0 (min r s - max l q) +
      |P-Q|^n * max 0 (r - max l (max s q))))

theorem cost_nonneg (B : Rect) (l r : ℝ) (n : ℕ) (s P q Q : ℝ) :
    0 ≤ cost B l r n s P q Q := by
  unfold cost
  have := B.area_nonneg
  positivity

theorem profile_error (B : Rect) (l r : ℝ) {n : ℕ} (hn : 1 ≤ n) (s P q Q : ℝ) :
    moment (volume.restrict (B.box l r)) n (profile s P) (profile q Q) =
      ENNReal.ofReal (cost B l r n s P q Q) := by
  unfold moment
  simp_rw [disjoint_error hn s P q Q]
  rw [lintegral_add_left (measurable_const.indicator (strip_measurable s q)),
    lintegral_add_left (measurable_const.indicator (strip_measurable q s)),
    lintegral_indicator (strip_measurable s q), lintegral_indicator (strip_measurable q s),
    lintegral_indicator (downstream_measurable _)]
  simp only [setLIntegral_const, Measure.restrict_apply (strip_measurable _ _),
    Measure.restrict_apply (downstream_measurable _), strip_box, downstream_box, Rect.volume_eq]
  rw [cost, ENNReal.ofReal_mul B.area_nonneg,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  simp only [clipped_real]
  ring

theorem actual_error (M Y Z b a t : ℝ) {x : ℝ} (hx : 1 < x)
    (B : Rect) (l r : ℝ) {n : ℕ} (hn : 1 ≤ n) (q Q : ℝ) :
    moment (volume.restrict (B.box l r)) n (actual M Y Z b a t x) (profile q Q) =
      ENNReal.ofReal (cost B l r n ((M-x)*t) (pressure x) q Q) := by
  rw [← profile_error B l r hn]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (actual_ae M Y Z b a t hx)] with z hz
  exact congrArg (fun u => ENNReal.ofReal (dist u (profile q Q z)^n)) hz

/-- Only one mismatch interval can have positive length. -/
theorem clipped_lengths (l r s q : ℝ) :
    max 0 (min r q - max l s) + max 0 (min r s - max l q) ≤
      min |s-q| (max 0 (r-l)) := by
  rcases le_total s q with h|h
  · rw [max_eq_left (sub_nonpos.mpr ((min_le_right r s).trans (h.trans (le_max_right l q)))),
      add_zero, abs_of_nonpos (sub_nonpos.mpr h)]
    refine le_min (max_le (by linarith) ?_) (max_le_max le_rfl ?_)
    · rw [neg_sub]
      exact sub_le_sub (min_le_right _ _) (le_max_right _ _)
    · exact sub_le_sub (min_le_left _ _) (le_max_left _ _)
  · rw [max_eq_left (sub_nonpos.mpr ((min_le_right r q).trans (h.trans (le_max_right l s)))),
      zero_add, abs_of_nonneg (sub_nonneg.mpr h)]
    exact le_min (max_le (sub_nonneg.mpr h) (sub_le_sub (min_le_right _ _) (le_max_right _ _)))
      (max_le_max le_rfl (sub_le_sub (min_le_left _ _) (le_max_left _ _)))

/-- The right hand side uses the reported front and plateau only.
The overlap term is restricted to the reported downstream volume. -/
def estimate (B : Rect) (l r : ℝ) (n : ℕ) (q Q δ ε : ℝ) :=
  B.area * ((|Q-1/2| + ε)^n * min δ (max 0 (r-l)) + ε^n * max 0 (r - max l q))

theorem cost_bound (B : Rect) (l r : ℝ) (n : ℕ) {s P q Q δ ε : ℝ}
    (hs : |s-q| ≤ δ) (hp : |P-Q| ≤ ε) :
    cost B l r n s P q Q ≤ estimate B l r n q Q δ ε := by
  have he : 0 ≤ ε := (abs_nonneg _).trans hp
  have hq : |Q-1/2| ≤ |Q-1/2| + ε := le_add_of_nonneg_right he
  have hP : |P-1/2| ≤ |Q-1/2| + ε := by
    rw [add_comm]
    exact (abs_sub_le P Q (1/2)).trans (add_le_add hp le_rfl)
  have hL := (clipped_lengths l r s q).trans (min_le_min hs le_rfl)
  have hR : max 0 (r - max l (max s q)) ≤ max 0 (r - max l q) :=
    max_le_max le_rfl (sub_le_sub_left (max_le_max le_rfl (le_max_right _ _)) r)
  unfold cost estimate
  rw [← add_assoc]
  apply mul_le_mul_of_nonneg_left _ B.area_nonneg
  refine add_le_add ?_ (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hp _) hR
    (le_max_left _ _) (pow_nonneg he n))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hL (pow_nonneg ((abs_nonneg _).trans hq) n))
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hP _) (le_max_left _ _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hq _) (le_max_left _ _))

theorem secant (x y : ℝ) :
    pressure x - pressure y = (2/3) * (x+y) * (x-y) := by
  unfold pressure
  ring

theorem pressure_error {x y u δ : ℝ} (hx : 1 < x) (hy : 1 < y) (hxu : x ≤ u)
    (hyu : y ≤ u) (h : |x-y| ≤ δ) :
    |pressure x - pressure y| ≤ 4*u/3*δ := by
  have hδ := (abs_nonneg _).trans h
  rw [secant, abs_mul, abs_of_nonneg (show 0 ≤ (2/3)*(x+y) by linarith)]
  exact mul_le_mul (by linarith) h (abs_nonneg _) (by linarith)

/-- An independent error in the reported front and pressure can be added
to the uncertainty in the relative Mach number. -/
theorem proxy_bound (M Y Z b a t : ℝ) (B : Rect) (l r : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {x y u δ q Q η ε : ℝ} (hx : 1 < x) (hy : 1 < y) (hxu : x ≤ u) (hyu : y ≤ u)
    (h : |x-y| ≤ δ) (hs : |(M-y)*t-q| ≤ η) (hp : |pressure y-Q| ≤ ε) :
    moment (volume.restrict (B.box l r)) n (actual M Y Z b a t x) (profile q Q) ≤
      ENNReal.ofReal (estimate B l r n q Q (δ*|t| + η) (4*u/3*δ + ε)) := by
  rw [actual_error M Y Z b a t hx B l r hn]
  apply ENNReal.ofReal_le_ofReal
  apply cost_bound
  · refine (abs_sub_le _ ((M-y)*t) _).trans (add_le_add ?_ hs)
    rw [← sub_mul, sub_sub_sub_cancel_left, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  · exact (abs_sub_le _ (pressure y) _).trans
      (add_le_add (pressure_error hx hy hxu hyu h) hp)

theorem half_distance (n : ℕ) (u v w : ℝ) :
    ENNReal.ofReal ((1/2 : ℝ)^n) * ENNReal.ofReal (dist u v ^ n) ≤
      ENNReal.ofReal (1/2) * (ENNReal.ofReal (dist u w ^ n) +
        ENNReal.ofReal (dist v w ^ n)) := by
  have convex := (convexOn_pow (𝕜 := ℝ) n).2
  have h := convex (x := dist u w) dist_nonneg
    (y := dist v w) dist_nonneg (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_pow, mul_add]
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) h
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (dist_triangle_right u v w) (by norm_num)

theorem lower_bound {μ : Measure Vec} {n : ℕ} {u v w : Vec → ℝ} {R : ℝ≥0∞}
    (hu : Measurable u) (hw : Measurable w)
    (hl : moment μ n u w ≤ R) (hr : moment μ n v w ≤ R) :
    ENNReal.ofReal ((1/2 : ℝ)^n) * moment μ n u v ≤ R := by
  have hm : Measurable (fun z => ENNReal.ofReal (dist (u z) (w z) ^ n)) :=
    ((hu.dist hw).pow_const n).ennreal_ofReal
  have h := lintegral_mono (μ := μ) (f := fun z =>
    ENNReal.ofReal ((1/2 : ℝ)^n) * ENNReal.ofReal (dist (u z) (v z) ^ n))
    (g := fun z => ENNReal.ofReal (1/2) * (ENNReal.ofReal (dist (u z) (w z) ^ n) +
      ENNReal.ofReal (dist (v z) (w z) ^ n))) (fun z => half_distance n (u z) (v z) (w z))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add hl hr) (zero_le _)).trans ?_)
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
    mul_comm, ← mul_div_assoc, mul_one, ENNReal.add_div, ENNReal.add_halves]

def mean (u v : Vec → ℝ) (z : Vec) := (u z + v z)/2

theorem mean_error {μ : Measure Vec} (n : ℕ) {u v f : Vec → ℝ}
    (h : ∀ z, u z ≤ f z ∧ f z ≤ v z) :
    moment μ n f (mean u v) ≤ ENNReal.ofReal ((1/2 : ℝ)^n) * moment μ n u v := by
  unfold moment
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ dist_nonneg
  obtain ⟨hl,hu⟩ := h z
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hl.trans hu)), mean, abs_le]
  constructor <;> linarith

def observed (M t x : ℝ) := profile ((M-x)*t) (pressure x)

theorem observed_measurable (M t x : ℝ) : Measurable (observed M t x) :=
  profile_measurable _ _

theorem ordered (M : ℝ) {t x y : ℝ} (ht : 0 ≤ t) (hx : 1 ≤ x) (h : x ≤ y) :
    observed M t x ≤ observed M t y := by
  have hs : (M-y)*t ≤ (M-x)*t := mul_le_mul_of_nonneg_right (sub_le_sub_left h M) ht
  have hp : pressure x ≤ pressure y := by
    unfold pressure
    nlinarith
  have hu : 1/2 ≤ pressure x := by
    unfold pressure
    nlinarith
  intro z
  unfold observed profile
  by_cases he : (M-x)*t < z 0
  · rw [if_pos he, if_pos (hs.trans_lt he)]
    exact hp
  · rw [if_neg he]
    split
    · exact hu.trans hp
    · exact le_rfl

theorem actual_moment (M Y Z b a t : ℝ) {x : ℝ} (hx : 1 < x) {W : Set Vec}
    (w : Vec → ℝ) (n : ℕ) :
    moment (volume.restrict W) n (actual M Y Z b a t x) w =
      moment (volume.restrict W) n (observed M t x) w := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (actual_ae M Y Z b a t hx)] with z hz
  exact congrArg (fun u => ENNReal.ofReal (dist u (w z)^n)) hz

def center (M t L H : ℝ) : Vec → ℝ := mean (observed M t L) (observed M t H)

theorem center_measurable (M t L H : ℝ) : Measurable (center M t L H) :=
  ((observed_measurable M t L).add (observed_measurable M t H)).div_const _

theorem center_error (M Y Z b a : ℝ) {t L H x : ℝ} (ht : 0 ≤ t) (hL : 1 < L)
    (hx : x ∈ Icc L H) (W : Set Vec) (n : ℕ) :
    moment (volume.restrict W) n (actual M Y Z b a t x) (center M t L H) ≤
      ENNReal.ofReal ((1/2 : ℝ)^n) *
        moment (volume.restrict W) n (observed M t L) (observed M t H) := by
  rw [actual_moment M Y Z b a t (hL.trans_le hx.1)]
  exact mean_error n fun z =>
    ⟨ordered M ht hL.le hx.1 z, ordered M ht (hL.le.trans hx.1) hx.2 z⟩

/-- All measurable pressure estimators are allowed. A single pressure
profile constrained to be a solution is a smaller estimator class. -/
theorem minimax (M Y Z b a : ℝ) {t L H : ℝ} (ht : 0 ≤ t) (hL : 1 < L)
    (ho : L ≤ H) (W : Set Vec) (n : ℕ) (R : ℝ≥0∞) :
    (∃ w : Vec → ℝ, Measurable w ∧ ∀ x ∈ Icc L H,
      moment (volume.restrict W) n (actual M Y Z b a t x) w ≤ R) ↔
    ENNReal.ofReal ((1/2 : ℝ)^n) *
      moment (volume.restrict W) n (observed M t L) (observed M t H) ≤ R := by
  constructor
  · rintro ⟨w, hw, hc⟩
    have hl := hc L ⟨le_rfl,ho⟩
    have hh := hc H ⟨ho,le_rfl⟩
    rw [actual_moment M Y Z b a t hL] at hl
    rw [actual_moment M Y Z b a t (hL.trans_le ho)] at hh
    exact lower_bound (observed_measurable M t L) hw hl hh
  · intro h
    exact ⟨center M t L H, center_measurable M t L H,
      fun _ hx => (center_error M Y Z b a ht hL hx W n).trans h⟩

theorem box_minimax (M Y Z b a : ℝ) {t L H : ℝ} (ht : 0 ≤ t) (hL : 1 < L)
    (ho : L ≤ H) (B : Rect) (l r : ℝ) {n : ℕ} (hn : 1 ≤ n) (R : ℝ≥0∞) :
    (∃ w : Vec → ℝ, Measurable w ∧ ∀ x ∈ Icc L H,
      moment (volume.restrict (B.box l r)) n (actual M Y Z b a t x) w ≤ R) ↔
    ENNReal.ofReal ((1/2 : ℝ)^n *
      cost B l r n ((M-L)*t) (pressure L) ((M-H)*t) (pressure H)) ≤ R := by
  rw [minimax M Y Z b a ht hL ho, ENNReal.ofReal_mul (by positivity)]
  unfold observed
  rw [profile_error B l r hn]

/-- The p-th power of the pressure radius computed from two traces.
The scalar formula extends continuously to sonic data. -/
def radiusPower (B : Rect) (l r : ℝ) (n : ℕ) (M t L H : ℝ) :=
  (1/2 : ℝ)^n * cost B l r n ((M-L)*t) (pressure L) ((M-H)*t) (pressure H)

theorem radius_eq (B : Rect) (l r : ℝ) {n : ℕ} (hn : 1 ≤ n) (M t L H : ℝ) :
    ENNReal.ofReal (radiusPower B l r n M t L H) =
      ENNReal.ofReal ((1/2 : ℝ)^n) *
        moment (volume.restrict (B.box l r)) n (observed M t L) (observed M t H) := by
  rw [radiusPower, ENNReal.ofReal_mul (by positivity)]
  unfold observed
  rw [profile_error B l r hn]

theorem radius_continuous (B : Rect) (l r : ℝ) (n : ℕ) (M t : ℝ) :
    Continuous (fun w : ℝ × ℝ => radiusPower B l r n M t w.1 w.2) := by
  unfold radiusPower cost pressure
  fun_prop

theorem pair_closure {S : Set ℝ} {L H : ℝ} (hl : L ∈ closure S) (hh : H ∈ closure S)
    {g : ℝ × ℝ → ℝ≥0∞} (hc : Continuous g) {R : ℝ≥0∞}
    (h : ∀ x ∈ S, ∀ y ∈ S, g (x,y) ≤ R) : g (L,H) ≤ R := by
  have hmem : (L,H) ∈ closure (S ×ˢ S) := by
    rw [closure_prod_eq]
    exact ⟨hl,hh⟩
  have hsub : S ×ˢ S ⊆ {z | g z ≤ R} := fun z hz => h z.1 hz.1 z.2 hz.2
  have hclosed : IsClosed {z | g z ≤ R} := isClosed_le hc continuous_const
  exact closure_minimal hsub hclosed hmem

theorem radius_optimal (M Y Z b a t : ℝ) {S : Set ℝ} (hs : S ⊆ Ioi 1)
    {L H : ℝ} (hl : L ∈ closure S) (hh : H ∈ closure S)
    (B : Rect) (l r : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {w : Vec → ℝ} (hw : Measurable w) {R : ℝ≥0∞}
    (he : ∀ x ∈ S, moment (volume.restrict (B.box l r)) n (actual M Y Z b a t x) w ≤ R) :
    ENNReal.ofReal (radiusPower B l r n M t L H) ≤ R := by
  have hc : Continuous (fun z : ℝ × ℝ =>
      ENNReal.ofReal (radiusPower B l r n M t z.1 z.2)) :=
    ENNReal.continuous_ofReal.comp (radius_continuous B l r n M t)
  refine pair_closure hl hh hc ?_
  intro x hx y hy
  have hobs (z : ℝ) (hz : z ∈ S) :
      moment (volume.restrict (B.box l r)) n (observed M t z) w ≤ R :=
    (actual_moment M Y Z b a t (hs hz) w n).symm.le.trans (he z hz)
  dsimp only
  rw [radius_eq B l r hn]
  exact lower_bound (observed_measurable M t x) hw (hobs x hx) (hobs y hy)

theorem radius_attained (M Y Z b a : ℝ) {t L H x : ℝ} (ht : 0 ≤ t) (hL : 1 ≤ L)
    (hx : 1 < x) (h : x ∈ Icc L H) (B : Rect) (l r : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    moment (volume.restrict (B.box l r)) n (actual M Y Z b a t x) (center M t L H) ≤
      ENNReal.ofReal (radiusPower B l r n M t L H) := by
  rw [actual_moment M Y Z b a t hx, radius_eq B l r hn]
  exact mean_error n fun z =>
    ⟨ordered M ht hL h.1 z, ordered M ht hx.le h.2 z⟩

/-- An open lower endpoint causes no loss of sharpness. No coupled flow
is evaluated at the limiting sonic strength. -/
theorem response_minimax (M Y Z b a : ℝ) {t α β d e : ℝ} (ht : 0 ≤ t)
    (ha : 0 ≤ α) (hab : α ≤ β) (hd : d ≤ e) (he : 1/2 < e)
    (B : Rect) (l r : ℝ) {n : ℕ} (hn : 1 ≤ n) (R : ℝ≥0∞) :
    (∃ w : Vec → ℝ, Measurable w ∧ ∀ x ∈ candidates α β d e,
      moment (volume.restrict (B.box l r)) n (actual M Y Z b a t x) w ≤ R) ↔
    ENNReal.ofReal (radiusPower B l r n M t (recover β d) (recover α e)) ≤ R := by
  have ho := corner_order ha hab hd he
  have hc := closed_range ha hab hd he
  constructor
  · rintro ⟨w, hw, hr⟩
    exact radius_optimal M Y Z b a t (S := candidates α β d e) (fun _ hx => hx.1)
      (by rw [hc]; exact left_mem_Icc.mpr ho) (by rw [hc]; exact right_mem_Icc.mpr ho)
      B l r hn hw hr
  · intro h
    refine ⟨center M t (recover β d) (recover α e), center_measurable _ _ _ _, ?_⟩
    intro x hx
    exact (radius_attained M Y Z b a ht (recover_clipped (ha.trans hab) d).1 hx.1
      ((corners ha hab hd he).mp hx).2 B l r hn).trans h

theorem lp_eq (μ : Measure Vec) {n : ℕ} (hn : 1 ≤ n) (f g : Vec → ℝ) :
    eLpNorm (f-g) n μ = moment μ n f g ^ ((n : ℝ)⁻¹) := by
  have hn' : n ≠ 0 := Nat.ne_of_gt hn
  rw [eLpNorm_eq_lintegral_rpow_enorm (by exact_mod_cast hn') (by simp),
    ENNReal.toReal_natCast, one_div]
  congr 1
  apply lintegral_congr
  intro z
  rw [Pi.sub_apply, ENNReal.rpow_natCast, ← ofReal_norm_eq_enorm, dist_eq_norm,
    ENNReal.ofReal_pow (norm_nonneg _)]

theorem lp_le (μ : Measure Vec) {n : ℕ} (hn : 1 ≤ n) (f g : Vec → ℝ) (R : ℝ≥0∞) :
    eLpNorm (f-g) n μ ≤ R ↔ moment μ n f g ≤ R^n := by
  have h : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  rw [lp_eq μ hn, ← ENNReal.rpow_le_rpow_iff h, ENNReal.rpow_inv_rpow h.ne',
    ENNReal.rpow_natCast]

theorem response_lp_minimax (M Y Z b a : ℝ) {t α β d e : ℝ} (ht : 0 ≤ t)
    (ha : 0 ≤ α) (hab : α ≤ β) (hd : d ≤ e) (he : 1/2 < e)
    (B : Rect) (l r : ℝ) {n : ℕ} (hn : 1 ≤ n) (R : ℝ≥0∞) :
    (∃ w : Vec → ℝ, AEMeasurable w (volume.restrict (B.box l r)) ∧
      ∀ x ∈ candidates α β d e,
      eLpNorm (actual M Y Z b a t x - w) n (volume.restrict (B.box l r)) ≤ R) ↔
    ENNReal.ofReal (radiusPower B l r n M t (recover β d) (recover α e)) ^
      ((n : ℝ)⁻¹) ≤ R := by
  have h : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  simp_rw [lp_le _ hn]
  rw [← ENNReal.rpow_le_rpow_iff h, ENNReal.rpow_inv_rpow h.ne', ENNReal.rpow_natCast,
    ← response_minimax M Y Z b a ht ha hab hd he B l r hn]
  constructor
  · rintro ⟨w,hw,hR⟩
    refine ⟨hw.mk w, hw.measurable_mk, fun x hx => le_trans ?_ (hR x hx)⟩
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [hw.ae_eq_mk] with z hz
    simp only [hz]
  · rintro ⟨w,hw,hR⟩
    exact ⟨w, hw.aemeasurable, hR⟩

end Pressure
end Kasumi.Drive
end

#print axioms Kasumi.Drive.gas_pressure
#print axioms Kasumi.Drive.Pressure.profile_measurable
#print axioms Kasumi.Drive.Pressure.front_null
#print axioms Kasumi.Drive.Pressure.actual_value
#print axioms Kasumi.Drive.Pressure.actual_ae
#print axioms Kasumi.Drive.Pressure.Rect.area_nonneg
#print axioms Kasumi.Drive.Pressure.Rect.box_iff
#print axioms Kasumi.Drive.Pressure.Rect.measurable
#print axioms Kasumi.Drive.Pressure.Rect.volume_eq
#print axioms Kasumi.Drive.Pressure.Rect.finite
#print axioms Kasumi.Drive.Pressure.strip_measurable
#print axioms Kasumi.Drive.Pressure.downstream_measurable
#print axioms Kasumi.Drive.Pressure.strip_box
#print axioms Kasumi.Drive.Pressure.downstream_box
#print axioms Kasumi.Drive.Pressure.disjoint_error
#print axioms Kasumi.Drive.Pressure.clipped_real
#print axioms Kasumi.Drive.Pressure.cost_nonneg
#print axioms Kasumi.Drive.Pressure.profile_error
#print axioms Kasumi.Drive.Pressure.actual_error
#print axioms Kasumi.Drive.Pressure.clipped_lengths
#print axioms Kasumi.Drive.Pressure.cost_bound
#print axioms Kasumi.Drive.Pressure.secant
#print axioms Kasumi.Drive.Pressure.pressure_error
#print axioms Kasumi.Drive.Pressure.proxy_bound
#print axioms Kasumi.Drive.Pressure.half_distance
#print axioms Kasumi.Drive.Pressure.lower_bound
#print axioms Kasumi.Drive.Pressure.mean_error
#print axioms Kasumi.Drive.Pressure.observed_measurable
#print axioms Kasumi.Drive.Pressure.ordered
#print axioms Kasumi.Drive.Pressure.actual_moment
#print axioms Kasumi.Drive.Pressure.center_measurable
#print axioms Kasumi.Drive.Pressure.center_error
#print axioms Kasumi.Drive.Pressure.minimax
#print axioms Kasumi.Drive.Pressure.box_minimax
#print axioms Kasumi.Drive.Pressure.radius_eq
#print axioms Kasumi.Drive.Pressure.radius_continuous
#print axioms Kasumi.Drive.Pressure.pair_closure
#print axioms Kasumi.Drive.Pressure.radius_optimal
#print axioms Kasumi.Drive.Pressure.radius_attained
#print axioms Kasumi.Drive.Pressure.response_minimax
#print axioms Kasumi.Drive.Pressure.lp_eq
#print axioms Kasumi.Drive.Pressure.lp_le
#print axioms Kasumi.Drive.Pressure.response_lp_minimax
