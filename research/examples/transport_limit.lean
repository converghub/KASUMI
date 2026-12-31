import transport_bound
import ignition

/-! Shadowing in the nonunique limit. A single smooth delay field
is recovered from the terminal approximation and a positive tolerance.
Every material line then has a common history at all times, without
assuming that the approximation stays inside the active range. The
essential-supremum bound on the tube is sharp for a combined initial
and row-error budget up to 1/16. -/

noncomputable section
namespace Kasumi.TransportLimit
open Set Coupled General

section Growth

open TransportBound

variable {s t T m : ℝ} {a v y r M f : ℝ → ℝ}

theorem shape_bounds (x : ℝ) : 0 ≤ Trigger.shape 0 x ∧ Trigger.shape 0 x ≤ Real.sqrt x := by
  have e : Real.sqrt (max x 0) = Real.sqrt x := by
    rcases le_total x 0 with h|h
    · rw [max_eq_right h,Real.sqrt_zero,Real.sqrt_eq_zero_of_nonpos h]
    rw [max_eq_left h]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (Trigger.cut_bin x).1,?_⟩
  refine (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Trigger.cut_bin x).2).trans ?_
  change Real.sqrt ((0:ℝ)^2 + Trigger.active x) ≤ _
  rw [zero_pow (by decide : 2 ≠ 0),zero_add]
  exact (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq e

theorem active_root {x : ℝ} (hn : 0 ≤ x) (hx : x ≤ 1/4) :
    Trigger.shape 0 x = Real.sqrt x := by
  rw [Trigger.shape,Trigger.root,Trigger.active,Trigger.cut_active hx,mul_one,
    max_eq_left hn,min_eq_right (show x ≤ 1 by linarith only [hx])]
  norm_num

theorem phase_le {δ : ℝ} (hd : 0 < δ) (x : ℝ) : phase δ x ≤ Real.sqrt x := by
  rcases le_total x 0 with h|h
  · rw [phase_nonpos hd h]
    exact (div_nonpos_of_nonpos_of_nonneg h (by positivity)).trans (Real.sqrt_nonneg _)
  rw [phase_nonneg hd h,sub_le_iff_le_add,Real.sqrt_le_iff]
  exact ⟨by positivity,by linarith only [Real.sq_sqrt h,mul_nonneg hd.le (Real.sqrt_nonneg x)]⟩

theorem phase_ge {δ x : ℝ} (hd : 0 < δ) (h : 0 ≤ x) :
    Real.sqrt x - δ ≤ phase δ x := by
  rw [phase_nonneg hd h]
  exact sub_le_sub_right (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg δ))) _

theorem slope_lb {δ : ℝ} (hd : 0 < δ) (x : ℝ) :
    2 * Real.sqrt x ≤ slope δ (phase δ x) := by
  rcases le_total x 0 with h|h
  · rw [Real.sqrt_eq_zero_of_nonpos h,mul_zero]
    exact (slope_pos hd _).le
  unfold TransportBound.slope
  linarith only [phase_ge hd h,le_max_left (phase δ x) 0]

/-- Upper growth through a zero. The positive regularization is used
only as a test function, not in the differential inequality. -/
theorem upper_growth (c : Clock T a v) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hst : s ≤ t) {z g : ℝ → ℝ} (d : ∀ u ∈ Icc 0 T, HasDerivAt z (g u) u)
    (e : ∀ u ∈ Icc 0 T, g u ≤ 2*v u*Real.sqrt (z u)) :
    Real.sqrt (z t) - a t ≤ Real.sqrt (z s) - a s := by
  rcases le_total (z t) 0 with hn|hn
  · rw [Real.sqrt_eq_zero_of_nonpos hn]
    exact sub_le_sub (Real.sqrt_nonneg _) (clock_rise c hs ht hst)
  apply le_of_not_gt
  intro h
  let δ := ((Real.sqrt (z t) - a t) - (Real.sqrt (z s) - a s))/2
  have hd : 0 < δ := half_pos (sub_pos.mpr h)
  let F := fun u => phase δ (z u) - a u
  let G := fun u => g u / slope δ (phase δ (z u)) - v u
  have d' (u) (hu : u ∈ Icc 0 T) : HasDerivAt F (G u) u :=
    (phase_deriv hd (d u hu)).sub (c.da u hu)
  have l (u) (hu : u ∈ Icc 0 T) : G u ≤ 0 := by
    apply sub_nonpos.mpr
    apply (div_le_iff₀ (slope_pos hd _)).mpr
    exact (e u hu).trans ((show 2*v u*Real.sqrt (z u) = v u*(2*Real.sqrt (z u)) by ring).trans_le
      (mul_le_mul_of_nonneg_left (slope_lb hd _) (c.speed u hu)))
  have m : AntitoneOn F (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun u hu => (d' u hu).continuousAt.continuousWithinAt)
      (fun u hu => (d' u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu => l u (interior_subset hu))
  have k := m hs ht hst
  unfold F at k
  have b := phase_ge hd hn
  have q := phase_le hd (z s)
  unfold δ at b k q
  linarith only [b,k,q,h]

end Growth

section Frame

open TransportBound

variable {s t T m : ℝ} {a v y r M f : ℝ → ℝ}

structure Frame (T : ℝ) (a v y r M f : ℝ → ℝ) (m : ℝ) : Prop where
  time : 0 ≤ T
  clock : Clock T a v
  trace : Trace 0 T v y r
  budget : Budget T y r M f
  cap : M T ≤ m

namespace Frame
variable (p : Frame T a v y r M f m)
include p

theorem ordered : MonotoneOn M (Icc 0 T) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t h => (p.budget.dM t h).continuousAt.continuousWithinAt)
    (fun t h => (p.budget.dM t (interior_subset h)).hasDerivWithinAt)
    (fun t h => (abs_nonneg _).trans (p.budget.bound t (interior_subset h)))

theorem room (hs : s ∈ Icc 0 T) : M s ≤ m :=
  (p.ordered hs (right_mem_Icc.mpr p.time) hs.2).trans p.cap

theorem nonneg : 0 ≤ m := (p.budget.nonneg (right_mem_Icc.mpr p.time)).trans p.cap

theorem no_drain : MonotoneOn (fun s => y s + M s) (Icc 0 T) := by
  have d (u) (hu : u ∈ Icc 0 T) := (p.trace u hu).add (p.budget.dM u hu)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun t h => (d t h).continuousAt.continuousWithinAt)
    (fun t h => (d t (interior_subset h)).hasDerivWithinAt) ?_
  intro u h
  have hu := interior_subset h
  have g := mul_nonneg (mul_nonneg zero_le_two (p.clock.speed u hu)) (shape_bounds (y u)).1
  linarith only [g,(abs_le.mp (p.budget.bound u hu)).1]

theorem lower (hs : s ∈ Icc 0 T) : -m ≤ y s := by
  have e := p.no_drain (left_mem_Icc.mpr p.time) hs hs.1
  dsimp at e
  linarith only [e,p.room hs,(abs_le.mp p.budget.start).1]

theorem correct (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    Real.sqrt (y t) - a t ≤ Real.sqrt (y s + m - M s) - a s := by
  let z := fun u => y u + m - M u
  let g := fun u => 2 * v u * Trigger.shape 0 (y u) + r u - f u
  have d (u) (hu : u ∈ Icc 0 T) : HasDerivAt z (g u) u :=
    ((p.trace u hu).add_const m).sub (p.budget.dM u hu)
  have k (u) (hu : u ∈ Icc 0 T) : g u ≤ 2*v u*Real.sqrt (z u) := by
    have le : y u ≤ z u := by unfold z; linarith only [p.room hu]
    have e := (shape_bounds (y u)).2.trans (Real.sqrt_le_sqrt le)
    unfold g
    linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg zero_le_two (p.clock.speed u hu)),
      (abs_le.mp (p.budget.bound u hu)).2]
  have le : y t ≤ z t := by unfold z; linarith only [p.room ht]
  exact (sub_le_sub_right (Real.sqrt_le_sqrt le) _).trans
    (upper_growth p.clock hs ht hst d k)

theorem upper (hs : s ∈ Icc 0 T) : y s ≤ (a s + Real.sqrt m)^2 := by
  have e := p.correct (left_mem_Icc.mpr p.time) hs hs.1
  rw [p.clock.zero,sub_zero] at e
  have k : y 0 + m - M 0 ≤ m := by linarith only [(abs_le.mp p.budget.start).2]
  exact (Real.sqrt_le_iff.mp (show Real.sqrt (y s) ≤ a s + Real.sqrt m by
    linarith only [e,Real.sqrt_le_sqrt k])).2

theorem strip (hm : m ≤ 1/16) (hs : s ∈ Icc 0 T) : y s ≤ 1/4 := by
  have ha := p.clock.box s hs
  have g : Real.sqrt m ≤ 1/4 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hm]⟩
  have b := pow_le_pow_left₀ (add_nonneg ha.1 (Real.sqrt_nonneg m))
    (show a s + Real.sqrt m ≤ 1/2 by linarith only [ha.2,g]) 2
  exact (p.upper hs).trans (b.trans (by norm_num))

end Frame

end Frame

section Reversal

open TransportBound

variable {s t T m : ℝ} {a v y r M f : ℝ → ℝ}

namespace Frame
variable (p : Frame T a v y r M f m)
include p

/-- On a sufficiently accurate trace, any transfer above the remaining
error budget forces a minimum advance up to terminal time. -/
theorem advance (hm : m ≤ 1/16) (hs : s ∈ Icc 0 T) (h : m < y s) :
    Real.sqrt (y s - m) - a s ≤ Real.sqrt (y T) - a T := by
  let z := fun u => y u + M u - m
  let g := fun u => 2*v u*Trigger.shape 0 (y u) + r u + f u
  have seg (u) (hu : u ∈ Icc s T) : u ∈ Icc 0 T := ⟨hs.1.trans hu.1,hu.2⟩
  have lo (u) (hu : u ∈ Icc s T) : 0 < z u := by
    have e := p.no_drain hs (seg u hu) hu.1
    dsimp only at e
    unfold z
    linarith only [e,p.budget.nonneg hs,h]
  have hi (u) (hu : u ∈ Icc s T) : z u ≤ y u := by
    unfold z
    linarith only [p.room (seg u hu)]
  have d (u) (hu : u ∈ Icc s T) : HasDerivAt z (g u) u :=
    ((p.trace u (seg u hu)).add (p.budget.dM u (seg u hu))).sub_const m
  let F := fun u => Real.sqrt (z u) - a u
  let G := fun u => g u/(2*Real.sqrt (z u)) - v u
  have dr (u) (hu : u ∈ Icc s T) : HasDerivAt F (G u) u :=
    ((d u hu).sqrt (lo u hu).ne').sub (p.clock.da u (seg u hu))
  have k (u) (hu : u ∈ Icc s T) : 0 ≤ G u := by
    have e := seg u hu
    have w := (lo u hu).le.trans (hi u hu)
    refine sub_nonneg.mpr ((le_div_iff₀
      (mul_pos zero_lt_two (Real.sqrt_pos.mpr (lo u hu)))).mpr ?_)
    unfold g
    rw [active_root w (p.strip hm e)]
    linarith only [mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hi u hu)) (mul_nonneg zero_le_two (p.clock.speed u e)),
      (abs_le.mp (p.budget.bound u e)).1]
  have mono : MonotoneOn F (Icc s T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun u h => (dr u h).continuousAt.continuousWithinAt)
      (fun u h => (dr u (interior_subset h)).hasDerivWithinAt)
      (fun u h => k u (interior_subset h))
  have e := mono (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2) hs.2
  have q : y s-m ≤ z s := sub_le_sub_right (le_add_of_nonneg_right (p.budget.nonneg hs)) m
  exact (sub_le_sub_right (Real.sqrt_le_sqrt q) _).trans
    (e.trans (sub_le_sub_right (Real.sqrt_le_sqrt (hi T (right_mem_Icc.mpr hs.2))) _))

end Frame

def delay (A x : ℝ) := max (A - Real.sqrt x) 0

def radius (a m : ℝ) := m + 2*a*Real.sqrt m

namespace Frame
variable (p : Frame T a v y r M f m)
include p

theorem low_gap (hs : s ∈ Icc 0 T) :
    Evolve.start (a s - delay (a T) (y T)) - y s ≤ m := by
  have lo := p.lower hs
  have k := p.correct hs (right_mem_Icc.mpr p.time) hs.2
  have b := le_max_left (a T - Real.sqrt (y T)) 0
  change a T - Real.sqrt (y T) ≤ delay (a T) (y T) at b
  have h : max (a s - delay (a T) (y T)) 0 ≤ Real.sqrt (y s + m) := by
    refine max_le ?_ (Real.sqrt_nonneg _)
    have e := Real.sqrt_le_sqrt (sub_le_self (y s+m) (p.budget.nonneg hs))
    linarith only [k,b,e]
  have n : 0 ≤ y s+m := by linarith only [lo]
  have u := (Real.le_sqrt (le_max_right _ _) n).mp h
  unfold Evolve.start
  linarith only [u]

theorem high_gap (hm : m ≤ 1/16) (hs : s ∈ Icc 0 T)
    (hd : Real.sqrt (y T) ≤ a T) :
    y s - Evolve.start (a s - delay (a T) (y T)) ≤ m := by
  rw [delay,max_eq_left (sub_nonneg.mpr hd),Evolve.start]
  rcases le_or_gt (y s) m with hn|hn
  · exact (sub_le_self _ (sq_nonneg _)).trans hn
  have k := p.advance hm hs hn
  have g : Real.sqrt (y s-m) ≤ max (a s - (a T - Real.sqrt (y T))) 0 :=
    (show Real.sqrt (y s-m) ≤ a s - (a T - Real.sqrt (y T)) by
      linarith only [k]).trans (le_max_left _ _)
  linarith only [(Real.sqrt_le_iff.mp g).2]

theorem upper_radius (hs : s ∈ Icc 0 T) :
    y s - (a s)^2 ≤ radius (a s) m := by
  unfold radius
  linarith only [p.upper hs,Real.sq_sqrt p.nonneg]

end Frame

end Reversal

section Smooth

/-- Upper approximation to sqrt, including its extension by zero. -/
def roundRoot (e x : ℝ) :=
  Real.sqrt ((x + Real.sqrt (x^2 + e^4))/2)

/-- Lower approximation to the positive part. It vanishes exactly
on the negative half line. -/
def roundPos (e z : ℝ) := Real.sqrt (e^2 + Evolve.start z) - e

/-- Smooth, downward approximation of the ideal terminal delay.
Large budgets use the always active solution. -/
def choose (m A x : ℝ) :=
  if m ≤ 1/16 then
    roundPos (Real.sqrt m/2) (A - roundRoot (Real.sqrt m/2) x)
  else 0

variable {m e : ℝ}

theorem root_range (he : 0 ≤ e) (x : ℝ) :
    Real.sqrt x ≤ roundRoot e x ∧ roundRoot e x ≤ Real.sqrt x + e := by
  have lo : |x| ≤ Real.sqrt (x^2+e^4) :=
    (Real.sqrt_sq_eq_abs x).symm.le.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))
  have hi : Real.sqrt (x^2+e^4) ≤ |x|+e^2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    linarith only [sq_abs x,mul_nonneg (abs_nonneg x) (sq_nonneg e)]
  unfold roundRoot
  refine ⟨Real.sqrt_le_sqrt (by linarith only [lo,le_abs_self x]),
    Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
  rcases le_total x 0 with h|h
  · rw [Real.sqrt_eq_zero_of_nonpos h]
    rw [abs_of_nonpos h] at hi
    linarith only [hi,sq_nonneg e]
  rw [abs_of_nonneg h] at hi
  linarith only [Real.sq_sqrt h,hi,mul_nonneg (Real.sqrt_nonneg x) he,sq_nonneg e]

theorem pos_range (he : 0 ≤ e) (z : ℝ) :
    0 ≤ roundPos e z ∧ roundPos e z ≤ max z 0 ∧ max z 0 ≤ roundPos e z + e := by
  have hp : 0 ≤ max z 0 := le_max_right _ _
  unfold roundPos Evolve.start
  refine ⟨sub_nonneg.mpr ((Real.le_sqrt he (by positivity)).mpr
    (le_add_of_nonneg_right (sq_nonneg _))),?_,?_⟩
  · rw [sub_le_iff_le_add,Real.sqrt_le_iff]
    exact ⟨by positivity,by linarith only [mul_nonneg he hp]⟩
  rw [sub_add_cancel]
  exact (Real.le_sqrt hp (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))

theorem root_c1 (he : 0 < e) : ContDiff ℝ 1 (roundRoot e) := by
  have i : ContDiff ℝ 1 (fun x : ℝ => x) := contDiff_id
  have g : ContDiff ℝ 1 (fun x : ℝ => Real.sqrt (x^2+e^4)) :=
    ((i.pow 2).add contDiff_const).sqrt (fun _ => ne_of_gt (by positivity))
  refine ((i.add g).div_const 2).sqrt (fun x => ne_of_gt ?_)
  have lo : -x < Real.sqrt (x^2+e^4) :=
    (neg_le_abs _).trans_lt ((Real.lt_sqrt (abs_nonneg x)).mpr
      (by rw [sq_abs]; exact lt_add_of_pos_right _ (by positivity)))
  exact half_pos (by linarith only [lo])

theorem pos_c1 (he : 0 < e) : ContDiff ℝ 1 (roundPos e) := by
  have g : ContDiff ℝ 1 (fun z : ℝ => e^2 + Evolve.start z) :=
    contDiff_const.add Evolve.start_smooth
  exact (g.sqrt (fun x => ne_of_gt
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos he) (sq_nonneg _)))).sub contDiff_const

theorem choose_c1 (hm : 0 < m) {A x : Vec → ℝ}
    (ha : ContDiff ℝ 1 A) (hx : ContDiff ℝ 1 x) :
    ContDiff ℝ 1 (fun z => choose m (A z) (x z)) := by
  unfold choose
  split_ifs
  · have hs := half_pos (Real.sqrt_pos.mpr hm)
    exact (pos_c1 hs).comp (ha.sub ((root_c1 hs).comp hx))
  exact contDiff_const

theorem choose_range (m A x : ℝ) :
    0 ≤ choose m A x ∧ choose m A x ≤ delay A x := by
  unfold choose delay
  split_ifs
  · have he := div_nonneg (Real.sqrt_nonneg m) zero_le_two
    have g := pos_range he (A-roundRoot (Real.sqrt m/2) x)
    exact ⟨g.1,g.2.1.trans (max_le_max (sub_le_sub_left (root_range he x).1 A) le_rfl)⟩
  exact ⟨le_rfl,le_max_right _ _⟩

theorem choose_loss (hm : m ≤ 1/16) (A x : ℝ) :
    delay A x ≤ choose m A x + Real.sqrt m := by
  have lo := (choose_range m A x).1
  refine max_le ?_ (add_nonneg lo (Real.sqrt_nonneg _))
  rw [choose,if_pos hm]
  have he := div_nonneg (Real.sqrt_nonneg m) zero_le_two
  have g := pos_range he (A-roundRoot (Real.sqrt m/2) x)
  linarith only [(le_max_left _ _).trans g.2.2,(root_range he x).2]

end Smooth

section Shadow

open TransportBound

variable {s t T m : ℝ} {a v y r M f : ℝ → ℝ}

theorem radius_mono (m : ℝ) : Monotone (fun a => radius a m) :=
  fun _ _ h => add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h zero_le_two) (Real.sqrt_nonneg m))

theorem start_mono : Monotone Evolve.start :=
  fun x _ h => pow_le_pow_left₀ (le_max_right x 0) (max_le_max h le_rfl) 2

theorem delay_cost {A x z : ℝ} (hm : m ≤ 1/16) (hz : 0 ≤ z) :
    Evolve.start (z - choose m A x) - Evolve.start (z - delay A x) ≤ 2*z*Real.sqrt m := by
  let u := max (z - choose m A x) 0
  let w := max (z - delay A x) 0
  have h := choose_range m A x
  have hu : u ≤ z := max_le (sub_le_self _ h.1) hz
  have hw : w ≤ u := max_le_max (sub_le_sub_left h.2 _) le_rfl
  have hn : 0 ≤ w := le_max_right _ _
  have e : u ≤ w + Real.sqrt m := by
    refine max_le ?_ (add_nonneg hn (Real.sqrt_nonneg _))
    have l : z-delay A x ≤ w := le_max_left _ _
    linarith only [l,choose_loss hm A x]
  have g := mul_le_mul (show u+w ≤ 2*z by linarith only [hu,hw])
    (sub_le_iff_le_add'.mpr e) (sub_nonneg.mpr hw) (mul_nonneg zero_le_two hz)
  rw [← sq_sub_sq] at g
  exact g

namespace Frame
variable (p : Frame T a v y r M f m)
include p

theorem immediate (hs : s ∈ Icc 0 T) (hm : 1/16 ≤ m) :
    |y s - (a s)^2| ≤ radius (a s) m := by
  have g : 1/4 ≤ Real.sqrt m :=
    (Real.le_sqrt (by norm_num) p.nonneg).mpr (by linarith only [hm])
  have k := p.clock.box s hs
  refine abs_sub_le_iff.mpr ⟨p.upper_radius hs,?_⟩
  unfold radius
  linarith only [p.lower hs,mul_le_mul_of_nonneg_left
    (show a s ≤ 2*Real.sqrt m by linarith only [g,k.2]) k.1]

/-- One delay for the whole trajectory, not a different fit at each time. -/
theorem shadow (hs : s ∈ Icc 0 T) :
    |y s - Evolve.start (a s - choose m (a T) (y T))| ≤ radius (a s) m := by
  have ha := (p.clock.box s hs).1
  rcases le_or_gt m (1/16) with hm|hm
  · rw [abs_sub_le_iff]
    refine ⟨?_,?_⟩
    · rcases le_total (Real.sqrt (y T)) (a T) with h|h
      · have k := start_mono (sub_le_sub_left (choose_range m (a T) (y T)).2 (a s))
        exact ((sub_le_sub_left k _).trans (p.high_gap hm hs h)).trans
          (le_add_of_nonneg_right (by positivity))
      have e := choose_range m (a T) (y T)
      rw [delay,max_eq_right (sub_nonpos.mpr h)] at e
      rw [e.2.antisymm e.1,sub_zero,Evolve.start,max_eq_left ha]
      exact p.upper_radius hs
    unfold radius
    linarith only [delay_cost (A:=a T) (x:=y T) hm ha,p.low_gap hs]
  rw [choose,if_neg (not_le.mpr hm),sub_zero,Evolve.start,max_eq_left ha]
  exact p.immediate hs hm.le

end Frame

end Shadow

section Projection

open TransportBound

variable {b U Q ε η T m : ℝ} {w : Scalar} {x : X}

def endpoint (b U Q T : ℝ) (y : Vec) : X :=
  ![T,y 0 + (U+b*y 1)*T-Q,y 1,y 2]

theorem endpoint_c1 (b U Q T : ℝ) : ContDiff ℝ 1 (endpoint b U Q T) := by
  apply contDiff_pi.mpr
  intro i
  have d (j : Axis) : ContDiff ℝ 1 (fun y : Vec => y j) := contDiff_apply ℝ ℝ j
  fin_cases i
  · exact contDiff_const
  · exact ((d 0).add (((contDiff_const.add (contDiff_const.mul (d 1))).mul
      contDiff_const))).sub contDiff_const
  · exact d 1
  · exact d 2

theorem endpoint_eq (b U Q T : ℝ) (x : X) :
    endpoint b U Q T (Trigger.label b U Q x) = arc b U x T := by
  funext i
  fin_cases i <;> simp +decide [endpoint,Trigger.label,arc,Trigger.tangent,basis,Pi.single_apply]
  ring

def selector (b U Q T m : ℝ) (w : Scalar) (y : Vec) :=
  choose m (Trigger.amp b U Q (endpoint b U Q T y)) (w (endpoint b U Q T y))

def project (b U Q T m : ℝ) (w : Scalar) :=
  Ignition.wait b U Q (selector b U Q T m w)

theorem selector_c1 (b U Q T : ℝ) (hm : 0 < m) (hw : ContDiff ℝ 1 w) :
    ContDiff ℝ 1 (selector b U Q T m w) :=
  choose_c1 hm ((Trigger.amp_c1 b U Q).comp (endpoint_c1 b U Q T))
    (hw.comp (endpoint_c1 b U Q T))

theorem projected (b U Q T : ℝ) (hm : 0 < m) (hw : ContDiff ℝ 1 w) :
    Ignition.History b U Q 0 (project b U Q T m w) :=
  Ignition.waiting b U Q (selector_c1 b U Q T hm hw) (fun _ => (choose_range _ _ _).1)

theorem arc_shadow (b U Q : ℝ) (hw : ContDiff ℝ 1 w) (hx : x 0 ∈ Icc 0 T)
    (h : spent (w ∘ arc b U x) (defect b U Q 0 w ∘ arc b U x) T ≤ m) :
    |w x - project b U Q T m w x| ≤ radius (Trigger.amp b U Q x) m := by
  have g : Frame T (Trigger.amp b U Q ∘ arc b U x)
      (Trigger.speed b U Q ∘ arc b U x) (w ∘ arc b U x)
      (defect b U Q 0 w ∘ arc b U x)
      (spent (w ∘ arc b U x) (defect b U Q 0 w ∘ arc b U x))
      (fun s => |defect b U Q 0 w (arc b U x s)|) m :=
    ⟨hx.1.trans hx.2,arc_clock b U Q _ x,arc_trace b U Q 0 _ hw x,
      spent_budget T _ ((defect_cont b U Q 0 hw).comp (arc_cont b U x)),h⟩
  simpa only [Function.comp_apply,arc_here,project,Ignition.wait,selector,endpoint_eq] using g.shadow hx

theorem uniform_shadow (b U Q : ℝ) (hw : ContDiff ℝ 1 w) (hx : x 0 ∈ Icc 0 T)
    (hy : |w (arc b U x 0)| ≤ η)
    (he : ∀ t ∈ Icc 0 T, |defect b U Q 0 w (arc b U x t)| ≤ ε) :
    |w x - project b U Q T (η+T*ε) w x| ≤ radius (Trigger.amp b U Q x) (η+T*ε) :=
  arc_shadow b U Q hw hx (spent_le (y := w ∘ arc b U x)
    (hx.1.trans hx.2) hy ((defect_cont b U Q 0 hw).comp (arc_cont b U x)) he)

theorem inside (hx : x ∈ Trigger.tube b U Q) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    arc b U x s ∈ Trigger.tube b U Q := by
  refine ⟨?_,fun i => ?_⟩
  · rw [arc_time]; exact hs
  rw [arc,Trigger.label_along]
  exact hx.2 i

end Projection

section Fit

open TransportBound

variable {b U Q ε η T m : ℝ} {w : Scalar} {x : X}
variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I}

/-- A single exact coupled solution tracks the entire slab. The
spatial domain may be unbounded. -/
theorem global_rows (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : p.geo.zone = univ) (hw : ContDiff ℝ 1 w) (hm : 0 < m) (hc : η + T*ε ≤ m)
    (he : Carrier.Within (Ignition.trial p l h b U Q 0 w) ε)
    (hi : ∀ z : X, z 0 = 0 → |w z| ≤ η) :
    Ignition.Fitted p l h b U Q 0 (project b U Q T m w) ∧
    ∀ z : X, z 0 ∈ Icc 0 T →
      |w z - project b U Q T m w z| ≤ radius (Trigger.amp b U Q z) m := by
  refine ⟨Ignition.fit d hp (projected _ _ _ _ hm hw),fun z hz' => ?_⟩
  have r := (Ignition.defect_iff d hp hz hw Q 0 ε).mp he
  have k := spent_le (y := w ∘ arc b U z) (hz'.1.trans hz'.2)
    (hi _ (arc_time _ _ _ _)) ((defect_cont b U Q 0 hw).comp (arc_cont b U z))
    (ε := ε) (fun s _ => r (arc b U z s))
  exact arc_shadow b U Q hw hz' (k.trans hc)

/-- In the global zero-cost case the given field is itself an exact
history, including the material wall for positive and negative times. -/
theorem exact_global (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : p.geo.zone = univ) (hw : ContDiff ℝ 1 w)
    (he : Carrier.Within (Ignition.trial p l h b U Q 0 w) 0)
    (hi : ∀ z : X, z 0 = 0 → w z = 0) :
    Ignition.Fitted p l h b U Q 0 w := by
  have r (z : X) : Carrier.rate b U w z = Ignition.source b U Q 0 w z :=
    sub_eq_zero.mp (abs_nonpos_iff.mp ((Ignition.defect_iff d hp hz hw Q 0 0).mp he z))
  refine Ignition.fit d hp ⟨hw,hi,?_,r⟩
  intro z h
  have k (s : ℝ) : HasDerivAt (w ∘ arc b U z) 0 s := by
    have wall : Trigger.wall b U Q (arc b U z s) := by
      rwa [Trigger.wall,arc,Trigger.label_along]
    have e := arc_value b U hw z s
    rw [r,Ignition.source,Trigger.law_trace _ _ _ _ (.inr wall)] at e
    exact e
  have a := is_const_of_deriv_eq_zero (fun s => (k s).differentiableAt)
    (fun s => (k s).deriv) (z 0) 0
  rwa [Function.comp_apply,Function.comp_apply,arc_here,hi _ (arc_time _ _ _ _)] at a

def tubeRadius (m : ℝ) := m + Real.sqrt m / 4

theorem tube_rows_fit (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hw : ContDiff ℝ 1 w) (hm : 0 < m) (hc : η + ε ≤ m)
    (he : RowsOn (Ignition.trial p l h b U Q 0 w) (Trigger.tube b U Q) ε)
    (hi : ∀ z ∈ Trigger.tube b U Q, z 0 = 0 → |w z| ≤ η) :
    Ignition.Fitted p l h b U Q 0 (project b U Q 1 m w) ∧
    ∀ z ∈ Trigger.tube b U Q, |w z - project b U Q 1 m w z| ≤ tubeRadius m := by
  refine ⟨Ignition.fit d hp (projected _ _ _ _ hm hw),fun z hx => ?_⟩
  have r := (tube_rows d hp hw (input b U Q 0 w) (input_cont _ _ _ _ hw.continuous) hz).mp he
  have k := spent_le (y := w ∘ arc b U z) zero_le_one
    (hi _ (inside hx (left_mem_Icc.mpr zero_le_one)) (arc_time _ _ _ _))
    ((defect_cont b U Q 0 hw).comp (arc_cont b U z)) (ε := ε)
    (fun s hs => r _ (inside hx hs))
  rw [one_mul] at k
  refine (arc_shadow b U Q hw hx.1 (k.trans hc)).trans ?_
  exact (radius_mono m (Trigger.amp_tube b U Q hx)).trans_eq
    (by unfold radius tubeRadius; ring)

end Fit

section Pulse

open TransportBound

variable {b U Q ε η T m : ℝ} {w : Scalar} {x : X}

/-- A material initial perturbation with no row defect. -/
def pulse (b U Q m : ℝ) (x : X) :=
  (Trigger.amp b U Q x + Real.sqrt m*(4*Trigger.beta b U Q x))^2

theorem pulse_c1 (b U Q m : ℝ) : ContDiff ℝ 1 (pulse b U Q m) :=
  ((Trigger.amp_c1 b U Q).add
    (contDiff_const.mul (contDiff_const.mul (Trigger.beta_c1 b U Q)))).pow 2

theorem pulse_wall (m : ℝ) (hx : Trigger.wall b U Q x) : pulse b U Q m x = 0 := by
  simp [pulse,Trigger.amp_trace _ _ _ (.inr hx),Trigger.beta_wall _ _ _ hx]

theorem pulse_initial (b U Q : ℝ) (hm : 0 ≤ m)
    (hx : x 0 = 0) : |pulse b U Q m x| ≤ m := by
  have k := Trigger.beta_bounds b U Q x
  rw [pulse,Trigger.amp_trace _ _ _ (.inl hx),zero_add,abs_of_nonneg (sq_nonneg _)]
  have h := mul_le_of_le_one_right (Real.sqrt_nonneg m)
    (show 4*Trigger.beta b U Q x ≤ 1 by linarith only [k.2])
  exact (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (by norm_num) k.1)) h 2).trans_eq (Real.sq_sqrt hm)

theorem pulse_range (b U Q : ℝ) (hm : m ≤ 1/16) (x : X) :
    0 ≤ pulse b U Q m x ∧ pulse b U Q m x ≤ 1/4 := by
  obtain ⟨hn,he⟩ := Trigger.beta_bounds b U Q x
  obtain ⟨ha,hb⟩ := Trigger.amp_bounds b U Q x
  have g : Real.sqrt m ≤ 1/4 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hm]⟩
  have k := mul_le_of_le_one_right (Real.sqrt_nonneg m)
    (show 4*Trigger.beta b U Q x ≤ 1 by linarith only [he])
  have e : Trigger.amp b U Q x + Real.sqrt m*(4*Trigger.beta b U Q x) ≤ 1/2 := by
    linarith only [k,g,hb]
  exact ⟨sq_nonneg _,(pow_le_pow_left₀ (by positivity) e 2).trans (by norm_num)⟩

theorem pulse_rate (b U Q : ℝ) (hm : m ≤ 1/16) (x : X) :
    Carrier.rate b U (pulse b U Q m) x = Ignition.source b U Q 0 (pulse b U Q m) x := by
  have h := arc_value b U (pulse_c1 b U Q m) x (x 0)
  have g := ((arc_value b U (Trigger.amp_c1 b U Q) x (x 0)).add_const
    (Real.sqrt m*(4*Trigger.beta b U Q x))).pow 2
  have e : pulse b U Q m ∘ arc b U x =
      fun t => ((Trigger.amp b U Q ∘ arc b U x) t + Real.sqrt m*(4*Trigger.beta b U Q x))^2 := by
    funext t
    simp only [pulse,Function.comp_apply,arc,Trigger.beta_along]
  rw [e,arc_here] at h
  rw [arc_here,show Carrier.rate b U (Trigger.amp b U Q) x = Trigger.speed b U Q x from
    Trigger.amp_rate b U Q x] at g
  change _ = input b U Q 0 (pulse b U Q m) x
  obtain ⟨hn,hp⟩ := pulse_range b U Q hm x
  have hβ := (Trigger.beta_bounds b U Q x).1
  have ha := (Trigger.amp_bounds b U Q x).1
  rw [h.unique g,input_eq,active_root hn hp,pulse,Real.sqrt_sq (by positivity)]
  simp only [Function.comp_apply,arc_here]
  ring

theorem pulse_terminal (b U Q : ℝ) (hm : 0 ≤ m) :
    pulse b U Q m (Trigger.terminal U Q) = 1/64 + tubeRadius m := by
  rw [pulse,Trigger.amp_center b U Q rfl rfl rfl rfl,Trigger.beta_center b U Q rfl rfl rfl rfl]
  unfold tubeRadius
  linarith only [Real.sq_sqrt hm]
variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I}

theorem pulse_solution (d : Carrier.Pair p l h b U) (hp : Solution p) (Q : ℝ) (hm : m ≤ 1/16) :
    Solution (Ignition.trial p l h b U Q 0 (pulse b U Q m)) :=
  (Carrier.solution_iff d hp (pulse_c1 _ _ _ _) _).mpr
    (fun _ => Filter.Eventually.of_forall (pulse_rate b U Q hm))

end Pulse

section Price

open TransportBound

variable {b U Q ε η T m : ℝ} {w : Scalar} {x : X}

open MeasureTheory
variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I}

theorem unavoidable (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : p.geo.zone = univ) [Nonempty C] (hm : 0 ≤ m)
    (h : Ignition.Fitted p l h b U Q 0 w) {R : ℝ}
    (hr : ∀ᵐ z ∂volume.restrict (Trigger.tube b U Q), |pulse b U Q m z - w z| ≤ R) :
    tubeRadius m ≤ R := by
  have a := (Ignition.fitted_iff d hp hz).mp h
  have hc := ((pulse_c1 b U Q m).continuous.sub a.smooth.continuous).abs
  have k := (Trigger.tube_ae b U Q hc R).mp hr _ (Trigger.terminal_mem b U Q)
  have q := (Ignition.dominant a le_rfl (x:=Trigger.terminal U Q) zero_le_one).2
  rw [Trigger.path_center b U Q _ rfl rfl rfl rfl] at q
  rw [pulse_terminal _ _ _ hm] at k
  linarith only [q,(abs_sub_le_iff.mp k).1]

/-- One exact coupled solution may be selected separately for each
approximation. It must fit every point and time up to a common null set. -/
def Covers (p : Flow C E I) (l h : I) (b U Q m R : ℝ) :=
  ∀ η ε, η + ε ≤ m → ∀ w : Scalar, ContDiff ℝ 1 w →
    RowsOn (Ignition.trial p l h b U Q 0 w) (Trigger.tube b U Q) ε →
    (∀ z ∈ Trigger.tube b U Q, z 0 = 0 → |w z| ≤ η) →
    ∃ q, Ignition.Fitted p l h b U Q 0 q ∧
      ∀ᵐ z ∂volume.restrict (Trigger.tube b U Q), |w z - q z| ≤ R

theorem covers_upper (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) (hm : 0 < m)
    {R : ℝ} (hr : tubeRadius m ≤ R) : Covers p l h b U Q m R := by
  intro η ε hc y f r i
  obtain ⟨fit,g⟩ := tube_rows_fit d hp hz f hm hc r i
  refine ⟨_,fit,?_⟩
  filter_upwards [ae_restrict_mem (Trigger.tube_closed b U Q).measurableSet] with x hx
  exact (g x hx).trans hr

theorem covers_optimal (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : p.geo.zone = univ) [Nonempty C]
    (hm : m ∈ Ioc (0:ℝ) (1/16)) (Q R : ℝ) :
    Covers p l h b U Q m R ↔ tubeRadius m ≤ R := by
  have zone : Trigger.tube b U Q ⊆ p.geo.zone := by rw [hz]; exact subset_univ _
  refine ⟨?_,covers_upper d hp zone hm.1⟩
  intro cover
  have hpulse := pulse_c1 b U Q m
  have hr : RowsOn (Ignition.trial p l h b U Q 0 (pulse b U Q m)) (Trigger.tube b U Q) 0 := by
    refine (tube_rows d hp hpulse (Ignition.source b U Q 0 (pulse b U Q m)) (Ignition.source_continuous hpulse b U Q 0) zone).mpr ?_
    intro z _
    rw [pulse_rate b U Q hm.2,sub_self,abs_zero]
  obtain ⟨_,fit,r⟩ := cover m 0 (add_zero m).le _ hpulse hr (fun _ _ hi => pulse_initial b U Q hm.1.le hi)
  exact unavoidable d hp hz hm.1.le fit r

theorem covers_zero (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) {R : ℝ} (hr : 0 < R) :
    Covers p l h b U Q 0 R := by
  let z := min (R/2) 1
  have hz' : 0 < z := lt_min (half_pos hr) one_pos
  have e : tubeRadius (z^2) ≤ R := by
    have he : z ≤ 1 := min_le_right _ _
    have k : z ≤ R/2 := min_le_left _ _
    rw [tubeRadius,Real.sqrt_sq hz'.le]
    nlinarith only [hz',he,k]
  intro η ε h y f r i
  exact covers_upper d hp hz (sq_pos_of_pos hz') e η ε (h.trans (sq_nonneg _)) y f r i

end Price

end Kasumi.TransportLimit

end

#print axioms Kasumi.TransportLimit.shape_bounds
#print axioms Kasumi.TransportLimit.active_root
#print axioms Kasumi.TransportLimit.phase_le
#print axioms Kasumi.TransportLimit.phase_ge
#print axioms Kasumi.TransportLimit.slope_lb
#print axioms Kasumi.TransportLimit.upper_growth
#print axioms Kasumi.TransportLimit.Frame.ordered
#print axioms Kasumi.TransportLimit.Frame.room
#print axioms Kasumi.TransportLimit.Frame.nonneg
#print axioms Kasumi.TransportLimit.Frame.no_drain
#print axioms Kasumi.TransportLimit.Frame.lower
#print axioms Kasumi.TransportLimit.Frame.correct
#print axioms Kasumi.TransportLimit.Frame.upper
#print axioms Kasumi.TransportLimit.Frame.strip
#print axioms Kasumi.TransportLimit.Frame.advance
#print axioms Kasumi.TransportLimit.Frame.low_gap
#print axioms Kasumi.TransportLimit.Frame.high_gap
#print axioms Kasumi.TransportLimit.Frame.upper_radius
#print axioms Kasumi.TransportLimit.root_range
#print axioms Kasumi.TransportLimit.pos_range
#print axioms Kasumi.TransportLimit.root_c1
#print axioms Kasumi.TransportLimit.pos_c1
#print axioms Kasumi.TransportLimit.choose_c1
#print axioms Kasumi.TransportLimit.choose_range
#print axioms Kasumi.TransportLimit.choose_loss
#print axioms Kasumi.TransportLimit.radius_mono
#print axioms Kasumi.TransportLimit.start_mono
#print axioms Kasumi.TransportLimit.delay_cost
#print axioms Kasumi.TransportLimit.Frame.immediate
#print axioms Kasumi.TransportLimit.Frame.shadow
#print axioms Kasumi.TransportLimit.endpoint_c1
#print axioms Kasumi.TransportLimit.endpoint_eq
#print axioms Kasumi.TransportLimit.selector_c1
#print axioms Kasumi.TransportLimit.projected
#print axioms Kasumi.TransportLimit.arc_shadow
#print axioms Kasumi.TransportLimit.uniform_shadow
#print axioms Kasumi.TransportLimit.inside
#print axioms Kasumi.TransportLimit.global_rows
#print axioms Kasumi.TransportLimit.exact_global
#print axioms Kasumi.TransportLimit.tube_rows_fit
#print axioms Kasumi.TransportLimit.pulse_c1
#print axioms Kasumi.TransportLimit.pulse_wall
#print axioms Kasumi.TransportLimit.pulse_initial
#print axioms Kasumi.TransportLimit.pulse_range
#print axioms Kasumi.TransportLimit.pulse_rate
#print axioms Kasumi.TransportLimit.pulse_terminal
#print axioms Kasumi.TransportLimit.pulse_solution
#print axioms Kasumi.TransportLimit.unavoidable
#print axioms Kasumi.TransportLimit.covers_upper
#print axioms Kasumi.TransportLimit.covers_optimal
#print axioms Kasumi.TransportLimit.covers_zero
