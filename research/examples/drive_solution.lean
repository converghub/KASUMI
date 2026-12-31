import drive_pressure
import drive_cert
import validation
import drive
import onset

/-! WP 49. Invert a measurement of an actual coupled solution.
The single unknown strength fixes the planar geometry and mechanics.
The two thermal fields satisfy a separate balance and feedback law. -/
noncomputable section

namespace Kasumi.Drive
open Set Metric Validation

def lower (l : ℝ) := 4*l/3
def upper (k u : ℝ) := 4*u/3 + k*(2*u^2/3)
def ratio (k l u : ℝ) := 1 - lower l / upper k u
def update (k d u x : ℝ) := x - (response k x-d)/upper k u

variable {k l u c d r s x y : ℝ}

theorem lower_pos (hl : 1 ≤ l) : 0 < lower l := by unfold lower; linarith

theorem slope_order (hk : 0 ≤ k) (h : l ≤ u) : lower l ≤ upper k u := by
  unfold lower upper
  have n : 0 ≤ k * (2*u^2/3) := by positivity
  linarith

theorem upper_pos (hk : 0 ≤ k) (hu : 1 ≤ u) : 0 < upper k u :=
  (lower_pos hu).trans_le (slope_order hk le_rfl)

theorem ratio_range (hk : 0 ≤ k) (hl : 1 ≤ l) (h : l ≤ u) :
    ratio k l u ∈ Ico (0:ℝ) 1 := by
  have p := upper_pos hk (hl.trans h)
  exact ⟨sub_nonneg.mpr ((div_le_one p).mpr (slope_order hk h)),
    sub_lt_self _ (div_pos (lower_pos hl) p)⟩

theorem step_order (hk : 0 ≤ k) (hl : 1 ≤ l) (hlx : l ≤ x)
    (hxy : x ≤ y) (hyu : y ≤ u) :
    update k d u y - update k d u x ∈ Icc 0 (ratio k l u*(y-x)) := by
  have p := upper_pos hk (((hl.trans hlx).trans hxy).trans hyu)
  have h : lower l*(y-x) ≤ response k y-response k x ∧
      response k y-response k x ≤ upper k u*(y-x) := secant hk hl hlx hxy hyu
  have h₁ := (le_div_iff₀ p).mpr (show lower l*(y-x)/upper k u*upper k u ≤
      response k y-response k x by rw [div_mul_cancel₀ _ p.ne']; exact h.1)
  have h₂ := (div_le_iff₀ p).mpr (show response k y-response k x ≤ (y-x)*upper k u by
    rw [mul_comm]; exact h.2)
  rw [sub_div] at h₁ h₂
  unfold update ratio
  rw [sub_mul,div_mul_eq_mul_div]
  simp only [sub_div]
  constructor <;> linarith only [h₁,h₂]

theorem step_gain (hk : 0 ≤ k) (hl : 1 ≤ l) (hx : x ∈ Icc l u)
    (hy : y ∈ Icc l u) :
    dist (update k d u x) (update k d u y) ≤ ratio k l u * dist x y := by
  wlog h : y ≤ x generalizing x y
  · rw [dist_comm,dist_comm x]
    exact this hy hx (le_of_not_ge h)
  have z := step_order (d := d) hk hl hy.1 h hx.2
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg z.1,abs_of_nonneg (sub_nonneg.mpr h)]
  exact z.2

theorem step_change (hk : 0 ≤ k) (hu : 1 ≤ u) (x d : ℝ) :
    dist (update k d u x) x = |response k x-d| / upper k u := by
  rw [Real.dist_eq,update,sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,
    abs_of_pos (upper_pos hk hu)]

theorem fixed_response (hk : 0 ≤ k) (hu : 1 ≤ u) (x d : ℝ) :
    update k d u x = x ↔ response k x = d := by
  rw [← dist_eq_zero,step_change hk hu,div_eq_zero_iff,or_iff_left (upper_pos hk hu).ne',
    abs_eq_zero,sub_eq_zero]

structure Window (k d c r s : ℝ) : Prop where
  weight : 0 ≤ k
  openEnd : 1 < c-s
  radius : 0 ≤ r
  nested : r ≤ s
  fit : |response k c-d| ≤ lower (c-s)*r

namespace Window

theorem interval (w : Window k d c r s) : c-s ≤ c+s := by
  linarith [w.radius,w.nested]

theorem pos (w : Window k d c r s) : 1 < c+s :=
  w.openEnd.trans_le w.interval

theorem block (w : Window k d c r s) :
    Block (update k d (c+s)) c 1 r s (ratio k (c-s) (c+s)) := by
  have z := ratio_range w.weight w.openEnd.le w.interval
  refine ⟨by decide,w.radius,w.nested,z.1,z.2,?_,?_,Or.inl rfl⟩
  · rw [Function.iterate_one]
    intro x hx y hy
    rw [Real.closedBall_eq_Icc] at hx hy
    exact step_gain w.weight w.openEnd.le hx hy
  rw [Function.iterate_one,step_change w.weight w.pos.le,ratio,sub_sub_cancel,
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right w.fit (upper_pos w.weight w.pos.le).le

end Window

end Kasumi.Drive

namespace Kasumi.Drive
open General Coupled General.Axial Set

variable (M Y Z : ℝ) {a b x y k d : ℝ} {p q : Active.Mixed}

def Family (b a x : ℝ) (p : Active.Mixed) :=
  1 < x ∧ Onset.Closed (wave x) M Y Z b a (1/8) p

theorem canonical (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x) :
    Family M Y Z b a x (field M Y Z b a x) :=
  ⟨hx,Onset.closed (wave x) M Y Z hb ha (by norm_num) (by norm_num)
    (Ignition.active _ _ _ (by norm_num) (by norm_num))⟩

theorem complete_family (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hp : Family M Y Z b a x p) (hq : Family M Y Z b a x q) :
    Onset.SameFuture p q :=
  Onset.unique (wave x) M Y Z hb ha (by constructor <;> norm_num) hp.2 hq.2

theorem gas_eq (hp : Family M Y Z b a x p) (hq : Family M Y Z b a x q) (c : Bool) :
    p.field c gas = q.field c gas :=
  (hp.2.fixed c gas (by decide) (by decide)).1.trans
    (hq.2.fixed c gas (by decide) (by decide)).1.symm

theorem shock_eq (hp : Family M Y Z b a x p) (hq : Family M Y Z b a x q) :
    p.shock = q.shock := by
  have geo := hp.2.rows.geometry.trans hq.2.rows.geometry.symm
  have mode := hp.2.data.2.1.trans hq.2.data.2.1.symm
  funext s
  unfold Flow.shock
  apply Finset.sum_congr rfl
  intro i _
  by_cases pair : i = Onset.liquid ∨ i = Onset.solid
  · have e₁ : (p.face s i).mode = .through := hp.2.rows.mode s i pair
    have e₂ : (q.face s i).mode = .through := hq.2.rows.mode s i pair
    simp [Face.Pair.shock,e₁,e₂]
  push_neg at pair
  have ef (c : Bool) := (hp.2.fixed c i pair.1 pair.2).1.trans
    (hq.2.fixed c i pair.1 pair.2).1.symm
  have es (c : Bool) := (hp.2.fixed c i pair.1 pair.2).2.trans
    (hq.2.fixed c i pair.1 pair.2).2.symm
  simp only [Flow.face,geo,mode,ef,es]

/-- Downstream gas pressure and irreversible sheet heating at the axial front.
The definition uses only flow values and the measured sheet parameter. -/
def signal (k : ℝ) (p : Active.Mixed) :=
  (p.field true gas).pressure (p.geo.point (Shock.axis 1)) + k * p.shock (Shock.axis 1)

theorem channels (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hp : Family M Y Z b a x p) :
    (∀ z, (p.field true gas).pressure z = pressure x) ∧
    (∀ z, (p.field false gas).pressure z = 1/2) ∧
    (∀ t, p.shock (Shock.axis t) = heat x) := by
  have h := canonical M Y Z hb ha hp.1
  refine ⟨fun z => ?_,fun z => ?_,fun t => ?_⟩
  · rw [gas_eq M Y Z hp h]
    exact gas_pressure M Y Z b a hp.1 true z
  · rw [gas_eq M Y Z hp h]
    exact gas_pressure M Y Z b a hp.1 false z
  rw [shock_eq M Y Z hp h]
  have f := (Onset.event (wave x) M Y Z hb ha hM (1/8)
    (Trigger.path b M (wave x).Q (1/8)) t).2.2.2.2
  exact f.trans ((heat_of_strength _).trans (congrArg heat (wave_Q hp.1)))

theorem measured (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hp : Family M Y Z b a x p) (k : ℝ) : signal k p = response k x := by
  obtain ⟨u,_,v⟩ := channels M Y Z hb ha hM hp
  rw [signal,u,v,response]

def Observed (b a k d x : ℝ) (p : Active.Mixed) :=
  Family M Y Z b a x p ∧ signal k p = d

theorem observed_iff (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M) (hk : 0 ≤ k) :
    Observed M Y Z b a k d x p ↔
      1/2 < d ∧ x = recover k d ∧ Family M Y Z b a x p := by
  constructor
  · rintro ⟨hp,he⟩
    rw [measured M Y Z hb ha hM hp] at he
    have hd := (response_gt hk hp.1).trans_eq he
    have hr := recover_spec hk hd
    exact ⟨hd,(strict hk).injOn hp.1.le hr.1.le (he.trans hr.2.symm),hp⟩
  rintro ⟨hd,rfl,hp⟩
  exact ⟨hp,(measured M Y Z hb ha hM hp k).trans (recover_spec hk hd).2⟩

theorem identify (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M) (hk : 0 ≤ k) (d : ℝ) :
    (∃ x p, Observed M Y Z b a k d x p ∧
      ∀ y q, Observed M Y Z b a k d y q → y = x ∧ Onset.SameFuture p q) ↔ 1/2 < d := by
  constructor
  · rintro ⟨x,p,h,_⟩
    exact ((observed_iff M Y Z hb ha hM hk).mp h).1
  intro hd
  have hp := canonical M Y Z hb ha (recover_spec hk hd).1
  refine ⟨_,_,(observed_iff M Y Z hb ha hM hk).mpr ⟨hd,rfl,hp⟩,?_⟩
  intro y q hy
  obtain ⟨_,rfl,hq⟩ := (observed_iff M Y Z hb ha hM hk).mp hy
  exact ⟨rfl,complete_family M Y Z hb ha hp hq⟩

theorem possible_mach (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M) (l u α β : ℝ) :
    x ∈ candidates α β l u ↔
      ∃ p, Family M Y Z b a x p ∧ ∃ k ∈ Icc α β, signal k p ∈ Icc l u := by
  constructor
  · rintro ⟨hx,k,hk,h⟩
    have hp := canonical M Y Z hb ha hx
    exact ⟨_,hp,k,hk,by rwa [measured M Y Z hb ha hM hp]⟩
  rintro ⟨p,hp,k,hk,h⟩
  exact ⟨hp.1,k,hk,by rwa [← measured M Y Z hb ha hM hp]⟩

end Kasumi.Drive

namespace Kasumi.Drive
open General Coupled General.Axial Set Metric Validation

/-- The equality sets are full-measure sites because each canonical
candidate already satisfies the constituent and sheet laws. No
constraint on an exceptional set of extension values is added. -/
def sites (p : Active.Mixed) : Sites Bool Vec :=
  ⟨fun c => {x | Interior p c x}, {z | ∀ i, (p.face z i).Laws}⟩

theorem sites_domain {p : Active.Mixed} (h : Solution p) : Domain p (sites p) :=
  ⟨h.geometry,h.cover,h.regular,h.interior,h.transmission,
    fun _ _ hx => ((bulk_iff _ _ _).mp hx).1,
    fun _ hz i => ((face_iff _).mp (hz i)).1⟩

theorem sites_visible (p : Active.Mixed) : Visible p (sites p) :=
  ⟨fun _ r _ _ hx => ((bulk_iff _ _ _).mp hx).2 r,
    fun i r _ _ hz => ((face_iff _).mp (hz i)).2 r⟩

def problem (M Y Z b a k d : ℝ) : Problem ℝ Bool Vec Species Unit where
  field := field M Y Z b a
  sites x := sites (field M Y Z b a x)
  extra x _ := signal k (field M Y Z b a x) - d

variable (M Y Z : ℝ) {a b k d c r s x : ℝ}

namespace Window

theorem super (w : Window k d c r s) (hx : x ∈ closedBall c s) : 1 < x :=
  w.openEnd.trans_le ((Real.closedBall_eq_Icc ▸ hx : x ∈ Icc (c-s) (c+s)).1)

end Window

theorem extra_reading (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hx : 1 < x) (k d : ℝ) (i : Unit) :
    (problem M Y Z b a k d).extra x i = response k x - d :=
  congrArg (· - d) (measured M Y Z hb ha hM (canonical M Y Z hb ha hx) k)

theorem test_iff (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hx : 1 < x) (k d : ℝ) :
    (problem M Y Z b a k d).Exact x ↔ response k x = d := by
  constructor
  · intro h
    exact sub_eq_zero.mp ((extra_reading M Y Z hb ha hM hx k d ()).symm.trans (congrFun h.2 ()))
  intro h
  refine ⟨(canonical M Y Z hb ha hx).2.rows.solution,funext fun i => ?_⟩
  rw [extra_reading M Y Z hb ha hM hx,h,sub_self]
  rfl

def cost (k u : ℝ) : Row Bool Vec Species ⊕ Unit → ℝ :=
  Sum.elim (fun _ => 0) (fun _ => upper k u)

theorem constraints (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M) (w : Window k d c r s) :
    Bounds (problem M Y Z b a k d) (update k d (c+s)) c r (cost k (c+s)) := by
  have one (x : ℝ) (hx : x ∈ closedBall c r) : 1 < x :=
    w.super (closedBall_subset_closedBall w.nested hx)
  have sol (x : ℝ) (hx : x ∈ closedBall c r) :=
    (canonical M Y Z hb ha (one x hx)).2.rows.solution
  refine ⟨fun x hx => sites_domain (sol x hx),?_⟩
  intro x hx i
  cases i with
  | inl i =>
    change |rows (field M Y Z b a x) (sites (field M Y Z b a x)) i| ≤ 0 * _
    rw [captured (sol x hx) (sites_visible _)]
    simp
  | inr i =>
    change |(problem M Y Z b a k d).extra x i| ≤ upper k (c+s) * _
    rw [extra_reading M Y Z hb ha hM (one x hx),step_change w.weight w.pos.le,
      mul_div_cancel₀ _ (upper_pos w.weight w.pos.le).ne']

theorem consistent (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M) (w : Window k d c r s) :
    Consistent (problem M Y Z b a k d) (update k d (c+s)) c s := by
  refine ⟨fun _ _ => sites_visible _,?_⟩
  intro x hx hz
  have h := congrFun (split_residual.mp hz).2 ()
  rw [extra_reading M Y Z hb ha hM (w.super hx)] at h
  exact (fixed_response w.weight w.pos.le x d).mpr (sub_eq_zero.mp h)

theorem validated (hb : 0 ≤ b) (ha : 0 ≤ a) (hM : 0 ≤ M) (w : Window k d c r s) :
    1/2 < d ∧
    Enclosed (problem M Y Z b a k d) (update k d (c+s)) c 1 r s
      (ratio k (c-s) (c+s)) (recover k d) ∧
    Observed M Y Z b a k d (recover k d) (field M Y Z b a (recover k d)) := by
  obtain ⟨x,h⟩ := enclose w.block (constraints M Y Z hb ha hM w)
    (consistent M Y Z hb ha hM w)
  have hx := w.super (closedBall_subset_closedBall w.nested h.inside)
  have f := (test_iff M Y Z hb ha hM hx k d).mp h.exact
  have hp := canonical M Y Z hb ha hx
  have a₀ : Observed M Y Z b a k d x (field M Y Z b a x) :=
    ⟨hp,(measured M Y Z hb ha hM hp k).trans f⟩
  obtain ⟨hd,he,_⟩ := (observed_iff M Y Z hb ha hM w.weight).mp a₀
  subst x
  exact ⟨hd,h,a₀⟩

end Kasumi.Drive

namespace Kasumi.Drive
open Set Metric

variable {k l u x y : ℝ}

theorem response_lip (hk : 0 ≤ k)
    (hx : x ∈ Icc 1 u) (hy : y ∈ Icc 1 u) :
    |response k x - response k y| ≤ upper k u * |x-y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm,abs_sub_comm x]
    exact this hy hx (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr ((strict hk).monotoneOn hy.1 hx.1 h)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact (secant hk le_rfl hy.1 h hx.2).2

end Kasumi.Drive

namespace Kasumi.Drive

def runRadius (k d ε : ℚ) := min ε ((nearPoint k d-1)/4)

def runSteps (k d ε : ℚ) :=
  Nat.log2 ⌊slopeCap k d * d / runRadius k d ε⌋₊ + 1

def runCenter (k d ε : ℚ) := center (bisect k d (runSteps k d ε))

end Kasumi.Drive

namespace Kasumi.Drive
open Set Metric

variable {k d ε : ℚ}

theorem run_radius (hk : 0 ≤ k) (hd : 1/2 < d) (he : 0 < ε) :
    0 < runRadius k d ε ∧ runRadius k d ε ≤ ε ∧
    4*(runRadius k d ε:ℝ) ≤ (nearPoint k d:ℝ)-1 := by
  have h : 1 < nearPoint k d := by exact_mod_cast (near_spec hk hd).1
  refine ⟨lt_min he (by linarith),min_le_left _ _,?_⟩
  have hw := (min_le_right ε ((nearPoint k d-1)/4))
  exact_mod_cast (by unfold runRadius; linarith : 4*runRadius k d ε ≤ nearPoint k d - 1)

theorem run_steps (hk : 0 ≤ k) (hd : 1/2 < d) (he : 0 < ε) :
    (slopeCap k d:ℝ)*(d:ℝ) / 2 ^ runSteps k d ε < runRadius k d ε := by
  let u := slopeCap k d * d / runRadius k d ε
  let N := ⌊u⌋₊
  have h : N < 2^runSteps k d ε := by
    by_cases e : N = 0
    · rw [e]; positivity
    exact (Nat.log2_lt e).mp (Nat.lt_succ_self _)
  have hh : u < (2:ℚ)^runSteps k d ε := by simpa using Nat.lt_of_floor_lt (a := u) h
  have he' := (run_radius hk hd he).1
  have g : slopeCap k d * d / 2^runSteps k d ε < runRadius k d ε := by
    rw [div_lt_iff₀ (by positivity),mul_comm (runRadius _ _ _)]
    exact (div_lt_iff₀ he').mp hh
  exact_mod_cast g

theorem cap_eq (k d : ℚ) : (slopeCap k d:ℝ) = upper k (1+(d:ℝ)) := by
  simp only [slopeCap,upper,Rat.cast_add,Rat.cast_mul,Rat.cast_one,Rat.cast_div,
    Rat.cast_ofNat,Rat.cast_pow]

theorem center_inside (hk : 0 ≤ k) (hd : 1/2 < d) (n : ℕ) :
    (center (bisect k d n):ℝ) ∈ Icc 1 (1+(d:ℝ)) := by
  have h := bisect_spec hk d n
  have hu : ((bisect k d n).2:ℝ) ≤ 1+(d:ℝ) := by
    simpa only [span,if_pos hd,Rat.cast_add,Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).mpr (bisect_top k d n)
  rw [center_cast]
  constructor <;> linarith only [h.sonic,h.low,h.high,hu]

theorem run_error (hk : 0 ≤ k) (hd : 1/2 < d) (he : 0 < ε) :
    upper k (1+(d:ℝ)) * |recover k d - (runCenter k d ε:ℝ)| < runRadius k d ε := by
  have h := run_steps hk hd he
  rw [cap_eq] at h
  have hu : (0:ℝ) < d := by exact_mod_cast (by linarith : 0 < d)
  have h₁ := upper_pos (by exact_mod_cast hk : 0 ≤ (k:ℝ))
    (le_add_of_nonneg_right hu.le : (1:ℝ) ≤ 1 + d)
  have b := bisect_error hk d (runSteps k d ε)
  rw [span,if_pos hd,pow_succ] at b
  rw [mul_div_assoc] at h
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left _ h₁.le) h
  unfold runCenter
  exact b.trans (div_le_div_of_nonneg_left hu.le (by positivity) (by linarith [show (0:ℝ) < 2^runSteps k d ε from by positivity]))

theorem run_spec (hk : 0 ≤ k) (hd : 1/2 < d) (he : 0 < ε) :
    Window k d (runCenter k d ε) (runRadius k d ε) (runRadius k d ε) := by
  have h₀ : (0:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : (1:ℝ)/2 < d := by simpa using (Rat.cast_lt (K := ℝ)).mpr hd
  have h₂ : 1 ≤ 1+(d:ℝ) := by linarith
  have h₃ : 1 ≤ upper k (1+(d:ℝ)) :=
    (show 1 ≤ lower 1 by norm_num [lower]).trans (slope_order h₀ h₂)
  have h := run_error hk hd he
  have he' := (le_mul_of_one_le_left (abs_nonneg _) h₃).trans_lt h
  have b := (abs_lt.mp he').2
  have m := near_spec hk hd
  have r := run_radius hk hd he
  have f : 1 < (runCenter k d ε:ℝ)-(runRadius k d ε:ℝ) := by
    linarith only [b,r.2.2,m.1,m.2]
  have p : 0 < (runRadius k d ε:ℝ) := by exact_mod_cast r.1
  refine ⟨h₀,f,p.le,le_rfl,?_⟩
  have j := recover_spec h₀ h₁
  have g := response_lip h₀ ⟨j.1.le,recover_upper hk hd⟩
    (center_inside hk hd (runSteps k d ε))
  rw [j.2,abs_sub_comm (d:ℝ)] at g
  exact (g.trans h.le).trans (le_mul_of_one_le_left p.le (by unfold lower; linarith))

end Kasumi.Drive

end

#print axioms Kasumi.Drive.lower_pos
#print axioms Kasumi.Drive.slope_order
#print axioms Kasumi.Drive.upper_pos
#print axioms Kasumi.Drive.ratio_range
#print axioms Kasumi.Drive.step_order
#print axioms Kasumi.Drive.step_gain
#print axioms Kasumi.Drive.step_change
#print axioms Kasumi.Drive.fixed_response
#print axioms Kasumi.Drive.Window.interval
#print axioms Kasumi.Drive.Window.pos
#print axioms Kasumi.Drive.Window.block
#print axioms Kasumi.Drive.canonical
#print axioms Kasumi.Drive.complete_family
#print axioms Kasumi.Drive.gas_eq
#print axioms Kasumi.Drive.shock_eq
#print axioms Kasumi.Drive.channels
#print axioms Kasumi.Drive.measured
#print axioms Kasumi.Drive.observed_iff
#print axioms Kasumi.Drive.identify
#print axioms Kasumi.Drive.possible_mach
#print axioms Kasumi.Drive.sites_domain
#print axioms Kasumi.Drive.sites_visible
#print axioms Kasumi.Drive.Window.super
#print axioms Kasumi.Drive.extra_reading
#print axioms Kasumi.Drive.test_iff
#print axioms Kasumi.Drive.constraints
#print axioms Kasumi.Drive.consistent
#print axioms Kasumi.Drive.validated
#print axioms Kasumi.Drive.response_lip
#print axioms Kasumi.Drive.run_radius
#print axioms Kasumi.Drive.run_steps
#print axioms Kasumi.Drive.cap_eq
#print axioms Kasumi.Drive.center_inside
#print axioms Kasumi.Drive.run_error
#print axioms Kasumi.Drive.run_spec
