import GeneralShockStrength
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! The independent variable is the normal Mach number in the frame of
a compressive wave. The laboratory velocity fixes a separate translation.
The response is a dimensionless scalar observation at a normalized event. -/
noncomputable section
namespace Kasumi.Drive
open General Set

def pressure (x : ℝ) := (4*x^2 - 1)/6
def heat (x : ℝ) := 2*(x^2 - 1)^3 / (9*x*(x^2 + 2))
def response (k x : ℝ) := pressure x + k * heat x

theorem pressure_of_strength (q : Shock.Strength) :
    q.R*q.down = pressure q.Q := by
  have h := q.Q_pos.ne'
  unfold Shock.Strength.down pressure Shock.Strength.R
  field_simp
  ring

theorem heat_of_strength (q : Shock.Strength) :
    q.loss = heat q.Q := by
  have h := q.Q_pos.ne'
  unfold Shock.Strength.loss heat Shock.Strength.R
  field_simp
  ring

variable {x y l u k d : ℝ}

theorem pressure_one : pressure 1 = 1/2 := by norm_num [pressure]

theorem heat_one : heat 1 = 0 := by norm_num [heat]

theorem response_one (k : ℝ) : response k 1 = 1/2 := by
  simp [response,pressure_one,heat_one]

theorem heat_nonneg (h : 1 ≤ x) : 0 ≤ heat x := by
  have hx : 0 ≤ x := zero_le_one.trans h
  have hp : 0 ≤ x^2-1 := by nlinarith
  unfold heat
  positivity

theorem heat_pos (h : 1 < x) : 0 < heat x := by
  have hx : 0 < x := zero_lt_one.trans h
  have hp : 0 < x^2-1 := by nlinarith
  unfold heat
  positivity

def heatSlope (x : ℝ) :=
  2*(x^2 - 1)^2 * (3*x^4 + 13*x^2 + 2) / (9*x^2*(x^2+2)^2)

theorem pressure_derivative (x : ℝ) :
    HasDerivAt pressure (4*x/3) x := by
  have hd := ((((hasDerivAt_id' x).pow 2).const_mul 4).sub_const 1).div_const 6
  apply hd.congr_deriv
  ring

theorem heat_derivative (hx : 1 ≤ x) :
    HasDerivAt heat (heatSlope x) x := by
  have h : 0 < x := zero_lt_one.trans_le hx
  have h₂ := (hasDerivAt_id' x).pow 2
  have hu := ((h₂.sub_const 1).pow 3).const_mul 2
  have hv := ((hasDerivAt_id' x).const_mul 9).mul (h₂.add_const 2)
  refine (hu.div hv (by dsimp; positivity)).congr_deriv ?_
  unfold heatSlope
  field_simp
  ring

theorem heat_slope_bounds (hx : 1 ≤ x) :
    0 ≤ heatSlope x ∧ heatSlope x ≤ 2*x^2/3 := by
  have h : 0 < x := zero_lt_one.trans_le hx
  have h2 : 0 ≤ x^2 - 1 := by nlinarith
  unfold heatSlope
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have hp : 0 ≤ 5*(x^2)^3 + 33*x^2*(x^2-1) + 24*(x^2-1) + 22 := by positivity
  linarith only [hp]

theorem response_derivative (k : ℝ) (hx : 1 ≤ x) :
    HasDerivAt (response k) (4*x/3 + k*heatSlope x) x :=
  (pressure_derivative x).add ((heat_derivative hx).const_mul k)

section

variable {x y l u k d : ℝ}

theorem heat_secant (hx : 1 ≤ x) (hxy : x ≤ y) (hyu : y ≤ u) :
    0 ≤ heat y - heat x ∧ heat y - heat x ≤ 2*u^2/3 * (y-x) := by
  rcases hxy.eq_or_lt with rfl|lt
  · simp
  have hc : ContinuousOn heat (Icc x y) :=
    fun z hz => (heat_derivative (hx.trans hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope heat heatSlope lt hc
    (fun _ h => heat_derivative (hx.trans h.1.le))
  have hz1 := hx.trans hz.1.le
  have en := (eq_div_iff (sub_pos.mpr lt).ne').mp eq
  rw [← en]
  have h := heat_slope_bounds hz1
  have h2 : 2*z^2/3 ≤ 2*u^2/3 := by nlinarith [hz.2.le.trans hyu]
  exact ⟨mul_nonneg h.1 (sub_nonneg.mpr hxy),
    mul_le_mul_of_nonneg_right (h.2.trans h2) (sub_nonneg.mpr hxy)⟩

theorem heat_strict : StrictMonoOn heat (Ici 1) := by
  intro x hx y hy hxy
  have h1 : 1 ≤ x := hx
  have hc : ContinuousOn heat (Icc x y) :=
    fun z hz => (heat_derivative (h1.trans hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope heat heatSlope hxy hc
    (fun _ h => heat_derivative (h1.trans h.1.le))
  have hz1 : 1 < z := h1.trans_lt hz.1
  have h2 : 0 < z^2-1 := by nlinarith
  have h : 0 < heatSlope z := by unfold heatSlope; positivity
  exact sub_pos.mp (((eq_div_iff (sub_pos.mpr hxy).ne').mp eq) ▸
    mul_pos h (sub_pos.mpr hxy))

theorem jump (k x y : ℝ) :
    response k y - response k x =
      2*(x+y)/3 * (y-x) + k*(heat y - heat x) := by
  unfold response pressure
  ring

theorem secant (hk : 0 ≤ k) (hl : 1 ≤ l) (hlx : l ≤ x) (hxy : x ≤ y) (hyu : y ≤ u) :
    4*l/3*(y-x) ≤ response k y - response k x ∧
    response k y - response k x ≤ (4*u/3+k*(2*u^2/3))*(y-x) := by
  have h := heat_secant (hl.trans hlx) hxy hyu
  rw [jump,add_mul,mul_assoc k]
  constructor
  · exact (mul_le_mul_of_nonneg_right (by linarith : 4*l/3 ≤ 2*(x+y)/3)
      (sub_nonneg.mpr hxy)).trans (le_add_of_nonneg_right (mul_nonneg hk h.1))
  · exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hxy))
      (mul_le_mul_of_nonneg_left h.2 hk)

theorem strict (hk : 0 ≤ k) : StrictMonoOn (response k) (Ici 1) := by
  intro x hx y _ lt
  have hm := (secant hk (le_refl 1) hx lt.le le_rfl).1
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos (by norm_num) (sub_pos.mpr lt)) hm)

theorem response_gt (hk : 0 ≤ k) (hx : 1 < x) : 1/2 < response k x := by
  rw [← response_one k]
  exact strict hk (le_refl (1:ℝ)) hx.le hx

theorem root (hk : 0 ≤ k) (hd : 1/2 < d) :
    ∃! x, 1 < x ∧ response k x = d := by
  have hc : ContinuousOn (response k) (Icc 1 (d+1)) :=
    fun z hz => (response_derivative k hz.1).continuousAt.continuousWithinAt
  have hu : 1 ≤ d+1 := by linarith
  have up : d ≤ response k (d+1) := by
    unfold response pressure
    nlinarith [mul_nonneg hk (heat_nonneg hu)]
  have hlo : response k 1 < d := (response_one k).trans_lt hd
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hu hc (show d ∈ _ from ⟨hlo.le,up⟩)
  have h1 : 1 < x := lt_of_le_of_ne hx.1 (fun h => by subst x; exact hlo.ne he)
  exact ⟨x,⟨h1,he⟩,fun _ hy => (strict hk).injOn hy.1.le h1.le (hy.2.trans he.symm)⟩

theorem root_iff (hk : 0 ≤ k) (d : ℝ) :
    (∃! x, 1 < x ∧ response k x = d) ↔ 1/2 < d := by
  constructor
  · rintro ⟨x,⟨hx,rfl⟩,_⟩
    exact response_gt hk hx
  · exact root hk

theorem response_change (hk : 0 ≤ k) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    2*(x+y)/3 * |y-x| ≤ |response k y - response k x| := by
  rcases le_total x y with h|h
  · apply le_trans _ (le_abs_self _)
    rw [abs_of_nonneg (sub_nonneg.mpr h),jump]
    exact le_add_of_nonneg_right (mul_nonneg hk (heat_secant hx h le_rfl).1)
  · rw [abs_sub_comm,abs_sub_comm (response k y)]
    apply le_trans _ (le_abs_self _)
    rw [abs_of_nonneg (sub_nonneg.mpr h),jump,add_comm x y]
    exact le_add_of_nonneg_right (mul_nonneg hk (heat_secant hy h le_rfl).1)

/-- The denominator uses only the trial value and a certified lower bound. -/
theorem residual_bound (hk : 0 ≤ k) (hl : 1 ≤ l) (hlx : l ≤ x)
    (hy : 1 ≤ y) (hd : response k x = d) :
    |y-x| ≤ 3 * |response k y-d| / (2*(l+y)) := by
  have h := response_change hk (hl.trans hlx) hy
  rw [hd] at h
  have h1 : 2*(l+y)/3 * |y-x| ≤ 2*(x+y)/3 * |y-x| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  rw [le_div_iff₀ (by linarith : 0 < 2*(l+y))]
  linarith only [h,h1]

end

section

variable {x y k d a b l u : ℝ}

/-- Extend the inverse to the threshold only for use as a lower endpoint.
One is never an admissible compressive shock. -/
def recover (k d : ℝ) :=
  if h : 0 ≤ k ∧ 1/2 < d then (root h.1 h.2).exists.choose else 1

theorem recover_spec (hk : 0 ≤ k) (hd : 1/2 < d) :
    1 < recover k d ∧ response k (recover k d) = d := by
  rw [recover,dif_pos (And.intro hk hd)]
  exact (root hk hd).exists.choose_spec

theorem recover_floor (k : ℝ) (hd : d ≤ 1/2) : recover k d = 1 :=
  dif_neg (not_and_of_not_right _ (not_lt.mpr hd))

theorem recover_clipped (hk : 0 ≤ k) (d : ℝ) :
    1 ≤ recover k d ∧ response k (recover k d) = max (1/2) d := by
  rcases le_or_gt d (1/2) with h|h
  · rw [recover_floor k h,response_one,max_eq_left h]
    exact ⟨le_rfl,rfl⟩
  · rw [max_eq_right h.le]
    exact ⟨(recover_spec hk h).1.le,(recover_spec hk h).2⟩

theorem coefficient_mono (h : a ≤ b) (hx : 1 ≤ x) : response a x ≤ response b x :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right h (heat_nonneg hx))

/-- Both the instrument coefficient and its reading may be uncertain.
All and only pairs consistent with the two independent ranges are used. -/
def candidates (a b l u : ℝ) : Set ℝ :=
  {x | 1 < x ∧ ∃ k ∈ Icc a b, response k x ∈ Icc l u}

theorem candidates_iff (hab : a ≤ b) (hlu : l ≤ u) :
    x ∈ candidates a b l u ↔ 1 < x ∧ l ≤ response b x ∧ response a x ≤ u := by
  constructor
  · rintro ⟨hx,k,⟨ha,hb⟩,⟨hl,hu⟩⟩
    exact ⟨hx,hl.trans (coefficient_mono hb hx.le),(coefficient_mono ha hx.le).trans hu⟩
  rintro ⟨hx,hl,hu⟩
  have hc : ContinuousOn (fun k => response k x) (Icc a b) :=
    continuousOn_const.add (continuousOn_id.mul continuousOn_const)
  have h0 : max l (response a x) ∈ Icc (response a x) (response b x) :=
    ⟨le_max_right _ _,max_le hl (coefficient_mono hab hx.le)⟩
  obtain ⟨k,hk,he⟩ := intermediate_value_Icc hab hc h0
  change response k x = max l (response a x) at he
  exact ⟨hx,k,hk,he.symm ▸ (show max l (response a x) ∈ Icc l u from
    ⟨le_max_left _ _,max_le hlu hu⟩)⟩

theorem feasible_iff (ha : 0 ≤ a) (hab : a ≤ b) (hlu : l ≤ u) :
    (candidates a b l u).Nonempty ↔ 1/2 < u := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨h,_,z⟩ := (candidates_iff hab hlu).mp hx
    exact (response_gt ha h).trans_le z
  intro hu
  obtain ⟨h,e⟩ := recover_spec ha hu
  exact ⟨recover a u,h,a,left_mem_Icc.mpr hab,by rw [e]; exact right_mem_Icc.mpr hlu⟩

theorem corners (ha : 0 ≤ a) (hab : a ≤ b) (hlu : l ≤ u) (hu : 1/2 < u) :
    x ∈ candidates a b l u ↔ 1 < x ∧ x ∈ Icc (recover b l) (recover a u) := by
  rw [candidates_iff hab hlu]
  refine and_congr_right fun hx => ?_
  have hb := ha.trans hab
  obtain ⟨hc,ec⟩ := recover_clipped hb l
  obtain ⟨hd,ed⟩ := recover_spec ha hu
  rw [mem_Icc, ← (strict hb).le_iff_le hc hx.le,← (strict ha).le_iff_le hx.le hd.le,
      ec,ed,max_le_iff,and_iff_right (response_gt hb hx).le]

theorem attained (ha : 0 ≤ a) (hab : a ≤ b) (hlu : l ≤ u) (hl : 1/2 < l) :
    candidates a b l u = Icc (recover b l) (recover a u) ∧
    recover b l ∈ candidates a b l u ∧ recover a u ∈ candidates a b l u := by
  have hu := hl.trans_le hlu
  obtain ⟨hc,ec⟩ := recover_spec (ha.trans hab) hl
  obtain ⟨hd,ed⟩ := recover_spec ha hu
  refine ⟨?_,⟨hc,b,right_mem_Icc.mpr hab,?_⟩,⟨hd,a,left_mem_Icc.mpr hab,?_⟩⟩
  · ext x
    rw [corners ha hab hlu hu]
    exact and_iff_right_of_imp (fun hx => hc.trans_le hx.1)
  · rw [ec]
    exact left_mem_Icc.mpr hlu
  · rw [ed]
    exact right_mem_Icc.mpr hlu

theorem open_corner (ha : 0 ≤ a) (hab : a ≤ b) (hlu : l ≤ u) (hl : l ≤ 1/2)
    (hu : 1/2 < u) : candidates a b l u = Ioc 1 (recover a u) := by
  ext x
  rw [corners ha hab hlu hu,recover_floor b hl,mem_Icc,mem_Ioc]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.le,h.2⟩⟩

theorem closed_range (ha : 0 ≤ a) (hab : a ≤ b) (hlu : l ≤ u) (hu : 1/2 < u) :
    closure (candidates a b l u) = Icc (recover b l) (recover a u) := by
  rcases le_or_gt l (1/2) with h|h
  · rw [open_corner ha hab hlu h hu,recover_floor b h,closure_Ioc (recover_spec ha hu).1.ne]
  rw [(attained ha hab hlu h).1,closure_Icc]

theorem corner_order (ha : 0 ≤ a) (hab : a ≤ b) (hlu : l ≤ u) (hu : 1/2 < u) :
    recover b l ≤ recover a u :=
  (nonempty_Icc.mp ((closed_range ha hab hlu hu) ▸ ((feasible_iff ha hab hlu).mpr hu).closure))

end

section

variable {x y k d a b l u L H : ℝ}

/-- A continuous monotone output has sharp marginal limits even when
the Mach-one endpoint of the input is not itself a shock. -/
theorem image_limits (ha : 0 ≤ a) (hab : a ≤ b) (hlu : l ≤ u) (hu : 1/2 < u)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 1))
    (hm : MonotoneOn f (Ici 1) ∨ AntitoneOn f (Ici 1)) :
    closure (f '' candidates a b l u) = uIcc (f (recover b l)) (f (recover a u)) := by
  let p := recover b l
  let q := recover a u
  have hp : 1 ≤ p := (recover_clipped (ha.trans hab) l).1
  have hq : 1 < q := (recover_spec ha hu).1
  have hpq : p ≤ q := corner_order ha hab hlu hu
  have eq : closure (candidates a b l u) = Icc p q := closed_range ha hab hlu hu
  have hi : Icc p q ⊆ Ici 1 := fun _ hz => hp.trans hz.1
  have hc : ContinuousOn f (Icc p q) := hf.mono hi
  have h1 : f '' Icc p q ⊆ closure (f '' candidates a b l u) := by
    rw [← eq] at hc ⊢
    exact hc.image_closure
  change _ = uIcc (f p) (f q)
  rcases hm with h|h
  · rw [uIcc_of_le (h hp hq.le hpq)]
    refine Subset.antisymm (closure_minimal ?_ isClosed_Icc) ((intermediate_value_Icc hpq hc).trans h1)
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨z1,hz1,hz2⟩ := (corners ha hab hlu hu).mp hz
    exact ⟨h hp z1.le hz1,h z1.le hq.le hz2⟩
  · rw [uIcc_of_ge (h hp hq.le hpq)]
    refine Subset.antisymm (closure_minimal ?_ isClosed_Icc) ((intermediate_value_Icc' hpq hc).trans h1)
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨z1,hz1,hz2⟩ := (corners ha hab hlu hu).mp hz
    exact ⟨h z1.le hq.le hz2,h hp z1.le hz1⟩

theorem heat_limits (ha : 0 ≤ a) (hab : a ≤ b) (hlu : l ≤ u) (hu : 1/2 < u) :
    closure (heat '' candidates a b l u) = Icc (heat (recover b l)) (heat (recover a u)) := by
  have hc : ContinuousOn heat (Ici 1) :=
    fun _ h => (heat_derivative h).continuousAt.continuousWithinAt
  have m := heat_strict.monotoneOn
  rw [image_limits ha hab hlu hu hc (.inl m), uIcc_of_le
    (m (recover_clipped (ha.trans hab) l).1 (recover_spec ha hu).1.le
      (corner_order ha hab hlu hu))]

theorem front_limits (ha : 0 ≤ a) (hab : a ≤ b) (hlu : l ≤ u) (hu : 1/2 < u) (M : ℝ) :
    closure ((fun x => M - x) '' candidates a b l u) = Icc (M - recover a u) (M - recover b l) := by
  have hc : ContinuousOn (fun x => M - x) (Ici 1) := continuousOn_const.sub continuousOn_id
  have m : AntitoneOn (fun x => M - x) (Ici 1) := fun _ _ _ _ h => sub_le_sub_left h M
  rw [image_limits ha hab hlu hu hc (.inr m), uIcc_of_ge
    (sub_le_sub_left (corner_order ha hab hlu hu) M)]

def covers (S : Set ℝ) (y r : ℝ) := ∀ x ∈ S, |x-y| ≤ r

theorem endpoints {S : Set ℝ} (h : closure S = Icc L H) (ho : L ≤ H) (z r : ℝ) :
    covers S z r ↔ H-z ≤ r ∧ z-L ≤ r := by
  constructor
  · intro h0
    have e : Icc L H ⊆ {x | |x-z| ≤ r} := by
      rw [← h]
      exact closure_minimal (fun x hx => h0 x hx)
        (isClosed_le (continuous_id.sub continuous_const).abs continuous_const)
    exact ⟨(abs_sub_le_iff.mp (show |H-z| ≤ r from e (right_mem_Icc.mpr ho))).1,
      (abs_sub_le_iff.mp (show |L-z| ≤ r from e (left_mem_Icc.mpr ho))).2⟩
  · rintro ⟨a,b⟩ x hx
    have h1 : x ∈ Icc L H := h ▸ (show x ∈ closure S from subset_closure hx)
    exact abs_sub_le_iff.mpr ⟨(sub_le_sub_right h1.2 z).trans a,(sub_le_sub_left h1.1 z).trans b⟩

theorem midpoint {S : Set ℝ} (h : closure S = Icc L H) (ho : L ≤ H) :
    covers S ((L+H)/2) ((H-L)/2) := (endpoints h ho _ _).mpr ⟨by linarith,by linarith⟩

theorem minimax {S : Set ℝ} (h : closure S = Icc L H) (ho : L ≤ H) (r : ℝ) :
    (∃ z, covers S z r) ↔ (H-L)/2 ≤ r := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨u,v⟩ := (endpoints h ho z r).mp hz
    linarith
  · intro hr
    exact ⟨(L+H)/2,fun x hx => (midpoint h ho x hx).trans hr⟩

theorem unique_center {S : Set ℝ} (h : closure S = Icc L H) (ho : L ≤ H) (z : ℝ) :
    covers S z ((H-L)/2) ↔ z = (L+H)/2 := by
  constructor
  · intro hz
    obtain ⟨u,v⟩ := (endpoints h ho _ _).mp hz
    linarith
  · rintro rfl
    exact midpoint h ho

theorem mach_minimax (ha : 0 ≤ a) (hab : a ≤ b) (hlu : l ≤ u) (hu : 1/2 < u) (r : ℝ) :
    (∃ z, covers (candidates a b l u) z r) ↔ (recover a u - recover b l)/2 ≤ r :=
  minimax (closed_range ha hab hlu hu) (corner_order ha hab hlu hu) r

theorem heat_minimax (ha : 0 ≤ a) (hab : a ≤ b) (hlu : l ≤ u) (hu : 1/2 < u) (r : ℝ) :
    (∃ z, covers (heat '' candidates a b l u) z r) ↔
      (heat (recover a u) - heat (recover b l))/2 ≤ r :=
  minimax (heat_limits ha hab hlu hu)
    (heat_strict.monotoneOn (recover_clipped (ha.trans hab) l).1 (recover_spec ha hu).1.le
      (corner_order ha hab hlu hu)) r

theorem front_minimax (ha : 0 ≤ a) (hab : a ≤ b) (hlu : l ≤ u) (hu : 1/2 < u)
    (M r : ℝ) :
    (∃ z, covers ((fun x => M-x) '' candidates a b l u) z r) ↔
      (recover a u - recover b l)/2 ≤ r := by
  rw [minimax (front_limits ha hab hlu hu M)
    (sub_le_sub_left (corner_order ha hab hlu hu) M) r, sub_sub_sub_cancel_left]

end

end Kasumi.Drive
end

/-! Executable rational enclosures. The rounded trial is not a prior
answer. A comparison of two rationals selects the next half interval. -/
namespace Kasumi.Drive
open General Set

def trialHeat (x : ℚ) := 2*(x^2 - 1)^3 / (9*x*(x^2 + 2))
def trial (k x : ℚ) := (4*x^2 - 1)/6 + k * trialHeat x
def span (d : ℚ) := if 1/2 < d then d else 0
def center (p : ℚ × ℚ) := (p.1+p.2)/2
def halve (k d : ℚ) (p : ℚ × ℚ) :=
  let c := center p
  if trial k c ≤ d then (c,p.2) else (p.1,c)

def bisect (k d : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1,1 + span d)
  | n+1 => halve k d (bisect k d n)

theorem heat_cast (x : ℚ) : (trialHeat x : ℝ) = heat x := by
  simp [trialHeat,heat]

theorem trial_cast (k x : ℚ) : (trial k x : ℝ) = response k x := by
  simp [trial,response,pressure,heat_cast]

theorem center_cast (p : ℚ × ℚ) : (center p : ℝ) = ((p.1 : ℝ)+p.2)/2 := by
  simp [center]

structure Brackets (x : ℝ) (p : ℚ × ℚ) : Prop where
  sonic : 1 ≤ (p.1 : ℝ)
  low : (p.1 : ℝ) ≤ x
  high : x ≤ (p.2 : ℝ)

variable {k d : ℚ} {p : ℚ × ℚ}

theorem initial (hk : 0 ≤ k) (d : ℚ) :
    Brackets (recover k d) (bisect k d 0) := by
  have h : (0:ℝ) ≤ k := by exact_mod_cast hk
  rw [bisect,span]
  split_ifs with hd
  · have hf : (1:ℝ)/2 < d := by simpa using ((Rat.cast_lt (K := ℝ)).mpr hd)
    obtain ⟨hx,he⟩ := recover_spec h hf
    have hu : (1:ℝ) ≤ 1 + d := by linarith
    have up : (d:ℝ) ≤ response k (1+d) := by
      unfold response pressure
      nlinarith [mul_nonneg h (heat_nonneg hu)]
    refine ⟨by simp,by simpa using hx.le,?_⟩
    simpa using ((strict h).le_iff_le hx.le hu).mp (he.le.trans up)
  · have hf : (d:ℝ) ≤ 1/2 := by simpa using ((Rat.cast_le (K := ℝ)).mpr (not_lt.mp hd))
    rw [recover_floor k hf]
    exact ⟨by simp,by simp,by simp⟩

theorem halve_preserves (hk : 0 ≤ k) (hp : Brackets (recover k d) p) :
    Brackets (recover k d) (halve k d p) := by
  have h : (0:ℝ) ≤ k := by exact_mod_cast hk
  have hc : (1:ℝ) ≤ center p := by
    rw [center_cast]
    linarith [hp.sonic,hp.low,hp.high]
  obtain ⟨hr,he⟩ := recover_clipped h d
  simp only [halve]
  split_ifs with hd
  · have hb := (Rat.cast_le (K := ℝ)).mpr hd
    rw [trial_cast] at hb
    refine ⟨hc,?_,hp.high⟩
    exact ((strict h).le_iff_le hc hr).mp (by rw [he]; exact hb.trans (le_max_right _ _))
  · have hb := (Rat.cast_lt (K := ℝ)).mpr (not_le.mp hd)
    rw [trial_cast] at hb
    refine ⟨hp.sonic,hp.low,?_⟩
    apply ((strict h).le_iff_le hr hc).mp
    rw [he]
    have hl := (strict h).monotoneOn (le_refl (1:ℝ)) hc hc
    rw [response_one] at hl
    exact max_le hl hb.le

theorem bisect_spec (hk : 0 ≤ k) (d : ℚ) (n : ℕ) :
    Brackets (recover k d) (bisect k d n) := by
  induction n with
  | zero => exact initial hk d
  | succ n ih => exact halve_preserves hk ih

theorem halve_width (k d : ℚ) (p : ℚ × ℚ) :
    (halve k d p).2 - (halve k d p).1 = (p.2-p.1)/2 := by
  simp only [halve]
  split_ifs <;> simp only [center] <;> ring

theorem bisect_width (k d : ℚ) (n : ℕ) :
    (bisect k d n).2 - (bisect k d n).1 = span d / 2^n := by
  induction n with
  | zero => simp [bisect]
  | succ n ih => rw [bisect,halve_width,ih,pow_succ,div_mul_eq_div_div]

theorem bisect_error (hk : 0 ≤ k) (d : ℚ) (n : ℕ) :
    |recover k d - (center (bisect k d n) : ℝ)| ≤ (span d : ℝ) / 2^(n+1) := by
  have h := bisect_spec hk d n
  have w : ((bisect k d n).2:ℝ) - (bisect k d n).1 = (span d : ℝ) / 2^n := by
    exact_mod_cast bisect_width k d n
  rw [center_cast,pow_succ,div_mul_eq_div_div,← w,abs_le]
  constructor <;> linarith [h.low,h.high]

theorem finite_tolerance (hk : 0 ≤ k) (d : ℚ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ m ≥ n, |recover k d - (center (bisect k d m) : ℝ)| < ε := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((span d : ℝ)/ε) (by norm_num : (1:ℝ) < 2)
  refine ⟨n,fun m hm => (bisect_error hk d m).trans_lt ?_⟩
  have hv : (span d : ℝ)/ε < 2^(m+1) :=
    hn.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ_of_le hm))
  rw [div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ hε).mp hv

section

/-- The two brackets enclose the lower and upper endpoints of the closure.
A nonzero distance between the brackets forces a lower error bound. -/
def Band (S : Set ℝ) (p q : ℚ × ℚ) :=
  ∃ L H : ℝ, closure S = Icc L H ∧ L ≤ H ∧
    L ∈ Icc (p.1 : ℝ) p.2 ∧ H ∈ Icc (q.1 : ℝ) q.2

def outside (p q : ℚ × ℚ) := (q.2-p.1)/2
def inside (p q : ℚ × ℚ) := max 0 ((q.1-p.2)/2)

theorem band_spec {S : Set ℝ} {p q : ℚ × ℚ} (h : Band S p q) :
    S ⊆ Icc (p.1 : ℝ) q.2 ∧
    covers S (center (p.1,q.2)) (outside p q) ∧
    (∀ z r, covers S z r → (inside p q : ℝ) ≤ r) ∧
    outside p q - inside p q ≤ ((p.2-p.1) + (q.2-q.1))/2 := by
  obtain ⟨L,H,hc,hv,⟨hl,hl'⟩,⟨hu,hu'⟩⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · have hsub := Icc_subset_Icc hl hu'
    rw [← hc] at hsub
    exact subset_closure.trans hsub
  · rw [endpoints hc hv,center_cast]
    simp only [outside,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat]
    constructor <;> linarith
  · intro z r hzr
    have hr := (minimax hc hv r).mp ⟨z,hzr⟩
    simp only [inside,Rat.cast_max,Rat.cast_zero,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat]
    exact max_le (by linarith) (by linarith)
  · unfold outside inside
    linarith [le_max_right (0:ℚ) ((q.1-p.2)/2)]

def heatBand (p : ℚ × ℚ) := (trialHeat p.1,trialHeat p.2)
def frontBand (M : ℚ) (p : ℚ × ℚ) := (M-p.2,M-p.1)

theorem heat_in {p : ℚ × ℚ} {x : ℝ} (h : Brackets x p) :
    heat x ∈ Icc ((heatBand p).1:ℝ) (heatBand p).2 := by
  simp only [heatBand,heat_cast]
  have m := heat_strict.monotoneOn
  have hx := h.sonic.trans h.low
  exact ⟨m h.sonic hx h.low,m hx (hx.trans h.high) h.high⟩

theorem front_in {p : ℚ × ℚ} {x : ℝ} (h : Brackets x p) (M : ℚ) :
    (M:ℝ)-x ∈ Icc ((frontBand M p).1:ℝ) (frontBand M p).2 := by
  simp only [frontBand,Rat.cast_sub]
  exact ⟨sub_le_sub_left h.high _,sub_le_sub_left h.low _⟩

theorem bisect_bands {a b l u : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) (hlu : l ≤ u)
    (hu : 1/2 < u) (M : ℚ) (n : ℕ) :
    let S := candidates a b l u
    let p := bisect b l n
    let q := bisect a u n
    Band S p q ∧ Band (heat '' S) (heatBand p) (heatBand q) ∧
      Band ((fun x => (M:ℝ)-x) '' S) (frontBand M q) (frontBand M p) := by
  have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hlu' : (l:ℝ) ≤ u := by exact_mod_cast hlu
  have hu' : (1:ℝ)/2 < u := by simpa using ((Rat.cast_lt (K := ℝ)).mpr hu)
  have hc := corner_order ha' hab' hlu' hu'
  have hx := bisect_spec (ha.trans hab) l n
  have hy := bisect_spec ha u n
  exact ⟨⟨_,_,closed_range ha' hab' hlu' hu',hc,⟨hx.low,hx.high⟩,hy.low,hy.high⟩,
    ⟨_,_,heat_limits ha' hab' hlu' hu',
      heat_strict.monotoneOn (hx.sonic.trans hx.low) (hy.sonic.trans hy.low) hc,
      heat_in hx,heat_in hy⟩,⟨_,_,front_limits ha' hab' hlu' hu' M,sub_le_sub_left hc _,
      front_in hy M,front_in hx M⟩⟩

end

end Kasumi.Drive
#print axioms Kasumi.Drive.pressure_of_strength
#print axioms Kasumi.Drive.heat_of_strength
#print axioms Kasumi.Drive.pressure_one
#print axioms Kasumi.Drive.heat_one
#print axioms Kasumi.Drive.response_one
#print axioms Kasumi.Drive.heat_nonneg
#print axioms Kasumi.Drive.heat_pos
#print axioms Kasumi.Drive.pressure_derivative
#print axioms Kasumi.Drive.heat_derivative
#print axioms Kasumi.Drive.heat_slope_bounds
#print axioms Kasumi.Drive.response_derivative
#print axioms Kasumi.Drive.heat_secant
#print axioms Kasumi.Drive.heat_strict
#print axioms Kasumi.Drive.jump
#print axioms Kasumi.Drive.secant
#print axioms Kasumi.Drive.strict
#print axioms Kasumi.Drive.response_gt
#print axioms Kasumi.Drive.root
#print axioms Kasumi.Drive.root_iff
#print axioms Kasumi.Drive.response_change
#print axioms Kasumi.Drive.residual_bound
#print axioms Kasumi.Drive.recover_spec
#print axioms Kasumi.Drive.recover_floor
#print axioms Kasumi.Drive.recover_clipped
#print axioms Kasumi.Drive.coefficient_mono
#print axioms Kasumi.Drive.candidates_iff
#print axioms Kasumi.Drive.feasible_iff
#print axioms Kasumi.Drive.corners
#print axioms Kasumi.Drive.attained
#print axioms Kasumi.Drive.open_corner
#print axioms Kasumi.Drive.closed_range
#print axioms Kasumi.Drive.corner_order
#print axioms Kasumi.Drive.image_limits
#print axioms Kasumi.Drive.heat_limits
#print axioms Kasumi.Drive.front_limits
#print axioms Kasumi.Drive.endpoints
#print axioms Kasumi.Drive.midpoint
#print axioms Kasumi.Drive.minimax
#print axioms Kasumi.Drive.unique_center
#print axioms Kasumi.Drive.mach_minimax
#print axioms Kasumi.Drive.heat_minimax
#print axioms Kasumi.Drive.front_minimax
#print axioms Kasumi.Drive.heat_cast
#print axioms Kasumi.Drive.trial_cast
#print axioms Kasumi.Drive.center_cast
#print axioms Kasumi.Drive.initial
#print axioms Kasumi.Drive.halve_preserves
#print axioms Kasumi.Drive.bisect_spec
#print axioms Kasumi.Drive.halve_width
#print axioms Kasumi.Drive.bisect_width
#print axioms Kasumi.Drive.bisect_error
#print axioms Kasumi.Drive.finite_tolerance
#print axioms Kasumi.Drive.band_spec
#print axioms Kasumi.Drive.heat_in
#print axioms Kasumi.Drive.front_in
#print axioms Kasumi.Drive.bisect_bands
