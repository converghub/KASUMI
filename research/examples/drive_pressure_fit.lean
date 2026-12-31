import drive_pressure

/-! Restrict the pressure estimator to one admissible strength.

The two limiting errors can be balanced by an admissible strength even
when the sonic endpoint is open. The imbalance of a trial strength gives
an explicit upper bound for the excess p-th moment. A rational example
exhibits strict separation from the unrestricted optimum in L². -/

noncomputable section
namespace Kasumi.Drive
open Coupled General Set MeasureTheory Validation.Moving
open scoped ENNReal

namespace Pressure

/-- The p-th power of the distance of two genuine pressure profiles.
Its scalar formula also takes a limiting sonic endpoint. -/
def discrepancy (B : Rect) (l r : ℝ) (n : ℕ) (M t x y : ℝ) :=
  cost B l r n ((M-x)*t) (pressure x) ((M-y)*t) (pressure y)

theorem ordered_sum {n : ℕ} (hn : 1 ≤ n) {u v w : ℝ} (ha : u ≤ v) (hb : v ≤ w) :
    dist u v ^ n + dist v w ^ n ≤ dist u w ^ n := by
  have h : dist u w = dist u v + dist v w := by
    rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (ha.trans hb)),
      abs_of_nonpos (sub_nonpos.mpr ha), abs_of_nonpos (sub_nonpos.mpr hb)]
    ring
  rw [h]
  exact pow_add_pow_le dist_nonneg dist_nonneg (Nat.ne_of_gt hn)

theorem moment_split (μ : Measure Vec) {n : ℕ} (hn : 1 ≤ n) {u v w : Vec → ℝ}
    (hu : Measurable u) (hv : Measurable v) (ha : u ≤ v) (hb : v ≤ w) :
    moment μ n u v + moment μ n v w ≤ moment μ n u w := by
  have hm : Measurable (fun z => ENNReal.ofReal (dist (u z) (v z) ^ n)) :=
    ((hu.dist hv).pow_const n).ennreal_ofReal
  unfold moment
  rw [← lintegral_add_left hm]
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (ordered_sum hn (ha z) (hb z))

theorem discrepancy_continuous (B : Rect) (l r : ℝ) (n : ℕ) (M t : ℝ) :
    Continuous (fun z : ℝ × ℝ => discrepancy B l r n M t z.1 z.2) := by
  unfold discrepancy cost pressure
  fun_prop

theorem discrepancy_nonneg (B : Rect) (l r : ℝ) (n : ℕ) (M t x y : ℝ) :
    0 ≤ discrepancy B l r n M t x y := cost_nonneg _ _ _ _ _ _ _ _

theorem discrepancy_symm (B : Rect) (l r : ℝ) (n : ℕ) (M t x y : ℝ) :
    discrepancy B l r n M t x y = discrepancy B l r n M t y x := by
  unfold discrepancy cost
  rw [abs_sub_comm (pressure x) (pressure y), max_comm ((M-x)*t), add_left_comm]

variable (B : Rect) (l r : ℝ) {n : ℕ}

theorem discrepancy_zero (hn : 1 ≤ n) (M t x : ℝ) :
    discrepancy B l r n M t x x = 0 := by
  have h : min r ((M-x)*t) ≤ max l ((M-x)*t) :=
    (min_le_right _ _).trans (le_max_right _ _)
  simp [discrepancy,cost,max_eq_left (sub_nonpos.mpr h),zero_pow (Nat.ne_of_gt hn)]

theorem discrepancy_eq (hn : 1 ≤ n) (M t x y : ℝ) :
    moment (volume.restrict (B.box l r)) n (observed M t x) (observed M t y) =
      ENNReal.ofReal (discrepancy B l r n M t x y) :=
  profile_error B l r hn _ _ _ _

theorem discrepancy_actual (hn : 1 ≤ n) (M Y Z b a t : ℝ) {x y : ℝ}
    (hx : 1 < x) (hy : 1 < y) :
    moment (volume.restrict (B.box l r)) n
      (actual M Y Z b a t x) (actual M Y Z b a t y) =
      ENNReal.ofReal (discrepancy B l r n M t x y) := by
  rw [actual_moment M Y Z b a t hx, ← discrepancy_eq B l r hn]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (actual_ae M Y Z b a t hy)] with z hz
  exact congrArg (fun v => ENNReal.ofReal (dist (observed M t x z) v ^ n)) hz

theorem discrepancy_split (hn : 1 ≤ n) (M : ℝ) {t x y z : ℝ}
    (ht : 0 ≤ t) (hx : 1 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    discrepancy B l r n M t x y + discrepancy B l r n M t y z ≤
      discrepancy B l r n M t x z := by
  have h := moment_split (volume.restrict (B.box l r)) hn
    (observed_measurable M t x) (observed_measurable M t y)
    (ordered M ht hx hxy) (ordered M ht (hx.trans hxy) hyz)
  rwa [discrepancy_eq B l r hn, discrepancy_eq B l r hn, discrepancy_eq B l r hn,
    ← ENNReal.ofReal_add (discrepancy_nonneg _ _ _ _ _ _ _ _)
      (discrepancy_nonneg _ _ _ _ _ _ _ _),
    ENNReal.ofReal_le_ofReal_iff (discrepancy_nonneg _ _ _ _ _ _ _ _)] at h

/-- The limiting left trace may be sonic. A strictly supersonic balance
exists whenever the right endpoint is supersonic. -/
theorem balance_of_diagonal {D : ℝ → ℝ → ℝ} {L H : ℝ}
    (hc : Continuous (fun z : ℝ × ℝ => D z.1 z.2))
    (h0 : ∀ x, D x x = 0) (hp : 0 ≤ D L H)
    (hl : 1 ≤ L) (hh : 1 < H) (ho : L ≤ H) :
    ∃ m ∈ Icc L H, 1 < m ∧ D L m = D m H := by
  let f := fun z => D L z - D z H
  have ha : Continuous (fun z : ℝ => (L,z)) := continuous_const.prodMk continuous_id
  have hb : Continuous (fun z : ℝ => (z,H)) := continuous_id.prodMk continuous_const
  have hf : Continuous f := (hc.comp ha).sub (hc.comp hb)
  have hmem : (0 : ℝ) ∈ Icc (f L) (f H) := by
    simp only [mem_Icc, f, h0]
    constructor <;> linarith
  obtain ⟨m, hm, hf0⟩ := intermediate_value_Icc ho hf.continuousOn hmem
  have he : D L m = D m H := sub_eq_zero.mp hf0
  by_cases h : 1 < m
  · exact ⟨m,hm,h,he⟩
  · have hem : m = L := le_antisymm ((le_of_not_gt h).trans hl) hm.1
    subst m
    exact ⟨H, right_mem_Icc.mpr ho, hh, he.symm.trans ((h0 L).trans (h0 H).symm)⟩

theorem balance_exists (hn : 1 ≤ n) (M t : ℝ) {L H : ℝ}
    (hl : 1 ≤ L) (hh : 1 < H) (ho : L ≤ H) :
    ∃ m ∈ Icc L H, 1 < m ∧
      discrepancy B l r n M t L m = discrepancy B l r n M t m H :=
  balance_of_diagonal (D := discrepancy B l r n M t) (discrepancy_continuous B l r n M t)
    (discrepancy_zero B l r hn M t) (discrepancy_nonneg B l r n M t L H) hl hh ho

theorem endpoint_bound (hn : 1 ≤ n) (M : ℝ) {t L H x z : ℝ} (ht : 0 ≤ t)
    (hL : 1 ≤ L) (hx : x ∈ Icc L H) (hz : z ∈ Icc L H) :
    discrepancy B l r n M t x z ≤
      max (discrepancy B l r n M t L z) (discrepancy B l r n M t z H) := by
  rcases le_total x z with h|h
  · have hs := discrepancy_split B l r hn M ht hL hx.1 h
    exact le_max_of_le_left ((le_add_of_nonneg_left
      (discrepancy_nonneg _ _ _ _ _ _ _ _)).trans hs)
  · have hs := discrepancy_split B l r hn M ht (hL.trans hz.1) h hx.2
    rw [discrepancy_symm B l r n M t x z]
    exact le_max_of_le_right ((le_add_of_nonneg_right
      (discrepancy_nonneg _ _ _ _ _ _ _ _)).trans hs)

/-- The two p-th moments of any candidate bracket the optimal p-th moment.
Their absolute difference bounds the loss from an inexact balance. -/
theorem balance_interval (hn : 1 ≤ n) (M : ℝ) {t L H m z : ℝ} (ht : 0 ≤ t)
    (hL : 1 ≤ L) (hm : m ∈ Icc L H) (hz : z ∈ Icc L H)
    (he : discrepancy B l r n M t L m = discrepancy B l r n M t m H) :
    discrepancy B l r n M t L m ∈
      Icc (min (discrepancy B l r n M t L z) (discrepancy B l r n M t z H))
        (max (discrepancy B l r n M t L z) (discrepancy B l r n M t z H)) := by
  rcases le_total z m with h|h
  · have ha := discrepancy_split B l r hn M ht hL hz.1 h
    have hb := discrepancy_split B l r hn M ht (hL.trans hz.1) h hm.2
    have hp := discrepancy_nonneg B l r n M t z m
    exact ⟨min_le_of_left_le ((le_add_of_nonneg_right hp).trans ha),
      le_max_of_le_right (he.le.trans ((le_add_of_nonneg_left hp).trans hb))⟩
  · have ha := discrepancy_split B l r hn M ht hL hm.1 h
    have hb := discrepancy_split B l r hn M ht (hL.trans hm.1) h hz.2
    have hp := discrepancy_nonneg B l r n M t m z
    exact ⟨min_le_of_right_le (((le_add_of_nonneg_left hp).trans hb).trans he.ge),
      le_max_of_le_left ((le_add_of_nonneg_right hp).trans ha)⟩

theorem upper_continues {S : Set ℝ} {D : ℝ → ℝ → ℝ}
    (hc : Continuous (fun w : ℝ × ℝ => D w.1 w.2))
    (z : ℝ) {R : ℝ≥0∞} (h : ∀ x ∈ S, ENNReal.ofReal (D x z) ≤ R) :
    ∀ x ∈ closure S, ENNReal.ofReal (D x z) ≤ R := by
  have hz : Continuous (fun x : ℝ => (x,z)) := continuous_id.prodMk continuous_const
  have hd : Continuous (fun x => ENNReal.ofReal (D x z)) :=
    ENNReal.continuous_ofReal.comp (hc.comp hz)
  have he : S ⊆ {x | ENNReal.ofReal (D x z) ≤ R} := h
  exact fun _ hx => closure_minimal he (isClosed_le hd continuous_const) hx

/-- Even when a limiting profile is not feasible, the larger of the
two endpoint costs is the least uniform bound for this candidate. -/
theorem fit_endpoints (hn : 1 ≤ n) (M Y Z b a : ℝ) {t L H z : ℝ} (ht : 0 ≤ t)
    {S : Set ℝ} (hs : S ⊆ Ioi 1) (hc : closure S = Icc L H) (hl : 1 ≤ L)
    (hz : z ∈ S) (R : ℝ≥0∞) :
    (∀ x ∈ S, moment (volume.restrict (B.box l r)) n
      (actual M Y Z b a t x) (actual M Y Z b a t z) ≤ R) ↔
    ENNReal.ofReal (max (discrepancy B l r n M t L z)
      (discrepancy B l r n M t z H)) ≤ R := by
  have hmem (x : ℝ) (hx : x ∈ S) : x ∈ Icc L H := hc ▸ subset_closure hx
  have ho := (hmem z hz).1.trans (hmem z hz).2
  have hm : Monotone ENNReal.ofReal := fun _ _ h => ENNReal.ofReal_le_ofReal h
  constructor
  · intro he
    have hu : ∀ x ∈ closure S, ENNReal.ofReal (discrepancy B l r n M t x z) ≤ R := by
      refine upper_continues (D := discrepancy B l r n M t)
        (discrepancy_continuous B l r n M t) z ?_
      intro x hx
      rw [← discrepancy_actual B l r hn M Y Z b a t (hs hx) (hs hz)]
      exact he x hx
    rw [hc] at hu
    rw [discrepancy_symm B l r n M t z H, hm.map_max]
    exact max_le (hu L (left_mem_Icc.mpr ho)) (hu H (right_mem_Icc.mpr ho))
  · intro he x hx
    rw [discrepancy_actual B l r hn M Y Z b a t (hs hx) (hs hz)]
    exact (hm (endpoint_bound B l r hn M ht hl (hmem x hx) (hmem z hz))).trans he

/-- A computable bracket for the best p-th power error, even for an
unbalanced candidate. Its width is exactly the absolute imbalance. -/
theorem balance_gap (hn : 1 ≤ n) (M : ℝ) {t L H m z : ℝ} (ht : 0 ≤ t)
    (hl : 1 ≤ L) (hm : m ∈ Icc L H) (hz : z ∈ Icc L H)
    (he : discrepancy B l r n M t L m = discrepancy B l r n M t m H) :
    max (discrepancy B l r n M t L z) (discrepancy B l r n M t z H) -
      discrepancy B l r n M t L m ∈
      Icc 0 |discrepancy B l r n M t L z - discrepancy B l r n M t z H| := by
  obtain ⟨ha,hb⟩ := balance_interval B l r hn M ht hl hm hz he
  refine ⟨sub_nonneg.mpr hb, ?_⟩
  rw [abs_sub_comm, ← max_sub_min_eq_abs]
  exact sub_le_sub_left ha _

/-- A balanced admissible strength realizes the smallest uniform error
over estimators restricted to one admissible coupled solution. -/
theorem fit_minimax (hn : 1 ≤ n) (M Y Z b a : ℝ) {t L H m : ℝ} (ht : 0 ≤ t)
    {S : Set ℝ} (hs : S ⊆ Ioi 1) (hc : closure S = Icc L H) (hl : 1 ≤ L)
    (hm : m ∈ S) (he : discrepancy B l r n M t L m = discrepancy B l r n M t m H)
    (R : ℝ≥0∞) :
    (∃ z ∈ S, ∀ x ∈ S, moment (volume.restrict (B.box l r)) n
      (actual M Y Z b a t x) (actual M Y Z b a t z) ≤ R) ↔
    ENNReal.ofReal (discrepancy B l r n M t L m) ≤ R := by
  have hmem (x : ℝ) (hx : x ∈ S) : x ∈ Icc L H := hc ▸ subset_closure hx
  constructor
  · rintro ⟨z,hz,hR⟩
    have hb := (balance_interval B l r hn M ht hl (hmem m hm) (hmem z hz) he).2
    exact (ENNReal.ofReal_le_ofReal hb).trans
      ((fit_endpoints B l r hn M Y Z b a ht hs hc hl hz R).mp hR)
  · intro hR
    refine ⟨m,hm,(fit_endpoints B l r hn M Y Z b a ht hs hc hl hm R).mpr ?_⟩
    rw [max_eq_left he.ge]
    exact hR

theorem fit_achieves (hn : 1 ≤ n) (M Y Z b a : ℝ) {t L H m : ℝ} (ht : 0 ≤ t)
    {S : Set ℝ} (hs : S ⊆ Ioi 1) (hc : closure S = Icc L H) (hl : 1 ≤ L)
    (hm : m ∈ S) (he : discrepancy B l r n M t L m = discrepancy B l r n M t m H) :
    ∀ x ∈ S, moment (volume.restrict (B.box l r)) n
      (actual M Y Z b a t x) (actual M Y Z b a t m) ≤
        ENNReal.ofReal (discrepancy B l r n M t L m) := by
  apply (fit_endpoints B l r hn M Y Z b a ht hs hc hl hm _).mpr
  rw [max_eq_left he.ge]

/-- The lower bound is the unrestricted optimum. Ordering supplies
the upper bound without an estimate of the spatial derivatives. -/
theorem fit_price (hn : 1 ≤ n) (M : ℝ) {t L H m : ℝ} (ht : 0 ≤ t)
    (hl : 1 ≤ L) (hm : m ∈ Icc L H)
    (he : discrepancy B l r n M t L m = discrepancy B l r n M t m H) :
    discrepancy B l r n M t L m ∈ Icc (radiusPower B l r n M t L H)
      (discrepancy B l r n M t L H / 2) := by
  constructor
  · have h₁ := discrepancy_eq B l r hn M t L m
    have h₂ := discrepancy_eq B l r hn M t H m
    rw [discrepancy_symm B l r n M t H m, ← he] at h₂
    have hb := lower_bound (observed_measurable M t L)
      (observed_measurable M t m) h₁.le h₂.le
    rw [← radius_eq B l r hn, ENNReal.ofReal_le_ofReal_iff
      (discrepancy_nonneg _ _ _ _ _ _ _ _)] at hb
    exact hb
  · have h := discrepancy_split B l r hn M ht hl hm.1 hm.2
    linarith only [h,he]

theorem fit_L1 (M : ℝ) {t L H m : ℝ} (ht : 0 ≤ t)
    (hl : 1 ≤ L) (hm : m ∈ Icc L H)
    (he : discrepancy B l r 1 M t L m = discrepancy B l r 1 M t m H) :
    discrepancy B l r 1 M t L m = radiusPower B l r 1 M t L H := by
  obtain ⟨h₁,h₂⟩ := fit_price B l r le_rfl M ht hl hm he
  have e : radiusPower B l r 1 M t L H = discrepancy B l r 1 M t L H / 2 := by
    unfold radiusPower discrepancy
    ring
  exact le_antisymm (h₂.trans e.ge) h₁

theorem response_balance (hn : 1 ≤ n) (M t : ℝ) {α β d e : ℝ}
    (ha : 0 ≤ α) (hab : α ≤ β) (hd : d ≤ e) (he : 1/2 < e) :
    ∃ m ∈ candidates α β d e,
      discrepancy B l r n M t (recover β d) m =
        discrepancy B l r n M t m (recover α e) := by
  obtain ⟨m,hm,hx,hbal⟩ := balance_exists B l r hn M t (recover_clipped (ha.trans hab) d).1
    (recover_spec ha he).1 (corner_order ha hab hd he)
  exact ⟨m, (corners ha hab hd he).mpr ⟨hx,hm⟩, hbal⟩

/-- The estimator must now be the pressure field of one candidate.
An admissible balancing strength exists by response_balance. -/
theorem response_fit_lp_minimax (hn : 1 ≤ n) (M Y Z b a : ℝ) {t α β d e m : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ α) (hab : α ≤ β) (hd : d ≤ e) (he : 1/2 < e)
    (hm : m ∈ candidates α β d e)
    (hb : discrepancy B l r n M t (recover β d) m =
      discrepancy B l r n M t m (recover α e)) (R : ℝ≥0∞) :
    (∃ z ∈ candidates α β d e, ∀ x ∈ candidates α β d e,
      eLpNorm (actual M Y Z b a t x - actual M Y Z b a t z) n
        (volume.restrict (B.box l r)) ≤ R) ↔
    ENNReal.ofReal (discrepancy B l r n M t (recover β d) m) ^
      ((n : ℝ)⁻¹) ≤ R := by
  have h : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  simp_rw [lp_le _ hn]
  rw [← ENNReal.rpow_le_rpow_iff h, ENNReal.rpow_inv_rpow h.ne', ENNReal.rpow_natCast]
  exact fit_minimax B l r hn M Y Z b a ht (fun _ hx => hx.1) (closed_range ha hab hd he)
    (recover_clipped (ha.trans hab) d).1 hm hb (R^n)

namespace Example

def unitRect : Rect := ⟨0,1,0,1,zero_le_one,zero_le_one⟩

theorem candidates_eq : candidates 0 0 (5/2) (35/6) = Icc 2 3 := by
  rw [(attained (le_refl 0) (le_refl 0) (by norm_num : (5:ℝ)/2 ≤ 35/6) (by norm_num)).1]
  have recover_zero {d x : ℝ} (hd : 1/2 < d) (hx : 1 < x) (e : response 0 x = d) :
      recover 0 d = x := by
    obtain ⟨h₁,h₂⟩ := recover_spec le_rfl hd
    exact (strict (le_refl 0)).injOn h₁.le hx.le (h₂.trans e.symm)
  rw [recover_zero (x := 2) (by norm_num) (by norm_num) (by norm_num [response,pressure]),
    recover_zero (x := 3) (by norm_num) (by norm_num) (by norm_num [response,pressure])]

theorem prices :
    radiusPower unitRect (11/32) 1 2 3 1 2 3 = 14/3 ∧
    discrepancy unitRect (11/32) 1 2 3 1 2 (5/2) = 49/8 ∧
    discrepancy unitRect (11/32) 1 2 3 1 (5/2) 3 = 49/8 := by
  norm_num [radiusPower, discrepancy, cost, Rect.area, unitRect, pressure, abs_eq_max_neg,
    max_def, min_def]

/-- At unit time the two endpoint fronts are at 1 and 0. The balancing
front is at 1/2. The exact squared radii differ by a factor 21/16. -/
theorem strict_L2 (Y Z b a : ℝ) (R : ℝ≥0∞) :
    let S := candidates 0 0 (5/2) (35/6)
    let μ := volume.restrict (unitRect.box (11/32) 1)
    let f := actual 3 Y Z b a 1
    ((∃ w : Vec → ℝ, Measurable w ∧ ∀ x ∈ S, moment μ 2 (f x) w ≤ R) ↔
      ENNReal.ofReal (14/3) ≤ R) ∧
    ((∃ z ∈ S, ∀ x ∈ S, moment μ 2 (f x) (f z) ≤ R) ↔
      ENNReal.ofReal (49/8) ≤ R) ∧ (49 : ℝ)/8 = 21/16 * (14/3) := by
  dsimp only
  rw [candidates_eq]
  have ht : (0:ℝ) ≤ 1 := zero_le_one
  have hl : (1:ℝ) < 2 := by norm_num
  have hh : (2:ℝ) ≤ 3 := by norm_num
  have hm : (5:ℝ)/2 ∈ Icc 2 3 := by norm_num
  have hn : 1 ≤ (2:ℕ) := by norm_num
  refine ⟨?_, ?_, by norm_num⟩
  · rw [box_minimax 3 Y Z b a ht hl hh unitRect (11/32) 1 hn]
    rw [← prices.1]
    rfl
  · rw [fit_minimax unitRect (11/32) 1 hn 3 Y Z b a ht
      (show Icc (2:ℝ) 3 ⊆ Ioi 1 from fun _ hx => hl.trans_le hx.1) (closure_Icc _ _)
      hl.le hm (prices.2.1.trans prices.2.2.symm), prices.2.1]

end Example

end Pressure
end Kasumi.Drive
end

#print axioms Kasumi.Drive.Pressure.ordered_sum
#print axioms Kasumi.Drive.Pressure.moment_split
#print axioms Kasumi.Drive.Pressure.discrepancy_continuous
#print axioms Kasumi.Drive.Pressure.discrepancy_nonneg
#print axioms Kasumi.Drive.Pressure.discrepancy_symm
#print axioms Kasumi.Drive.Pressure.discrepancy_zero
#print axioms Kasumi.Drive.Pressure.discrepancy_eq
#print axioms Kasumi.Drive.Pressure.discrepancy_actual
#print axioms Kasumi.Drive.Pressure.discrepancy_split
#print axioms Kasumi.Drive.Pressure.balance_of_diagonal
#print axioms Kasumi.Drive.Pressure.balance_exists
#print axioms Kasumi.Drive.Pressure.endpoint_bound
#print axioms Kasumi.Drive.Pressure.balance_interval
#print axioms Kasumi.Drive.Pressure.upper_continues
#print axioms Kasumi.Drive.Pressure.fit_endpoints
#print axioms Kasumi.Drive.Pressure.balance_gap
#print axioms Kasumi.Drive.Pressure.fit_minimax
#print axioms Kasumi.Drive.Pressure.fit_achieves
#print axioms Kasumi.Drive.Pressure.fit_price
#print axioms Kasumi.Drive.Pressure.fit_L1
#print axioms Kasumi.Drive.Pressure.response_balance
#print axioms Kasumi.Drive.Pressure.response_fit_lp_minimax
#print axioms Kasumi.Drive.Pressure.Example.candidates_eq
#print axioms Kasumi.Drive.Pressure.Example.prices
#print axioms Kasumi.Drive.Pressure.Example.strict_L2
