import transport_envelope

/-! Executable enclosures for the optimal heat-transfer radii.

The evaluator compute takes a Boolean (false for signed trials,
true for Forward), positive rational regularization d ≤ 1/4, row
tolerance r ≥ 0 and requested interval width τ > 0. It uses exact
formulas on proved branches and otherwise doubles a rational grid
until the interval width is smaller than τ. The time integrator
bounds the derivative over the full step with outward rounding
including the square roots. The material-label error is controlled
by order in the label, uniformly in d. Termination follows from an
a priori proof, while actual acceptance uses the computed width.

The mixed evaluator encloses radii for real parameters in rational
boxes. The main results are real_precision, compute_valid,
compute_rows, interval_data_rows, capped_nonattainment and
missed_by_centre. They
apply to the two-carrier model and the unit-time material tube
specified in transport_transition and transport_envelope. -/

noncomputable section
namespace Kasumi.TransportGrid
open Set Coupled General

section Rounding

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M k : ℕ} {x d a r : ℚ}

/-- Outward-rounded rational bounds. D is the positive denominator,
so one unit of rounding is 1/D. -/
structure Box where
  lo : ℚ
  hi : ℚ
  deriving Repr

def encloses (b : Box) (z : ℝ) := (b.lo:ℝ) ≤ z ∧ z ≤ (b.hi:ℝ)

def width (b : Box) := b.hi-b.lo

def middle (b : Box) := (b.lo+b.hi)/2

theorem midpoint {b : Box} {z : ℝ} (h : encloses b z) :
    |(middle b:ℝ)-z| ≤ (width b:ℝ)/2 := by
  rw [middle,width,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,Rat.cast_sub,abs_le]
  constructor <;> linarith only [h.1,h.2]

def down (D : ℕ) (x : ℚ) : ℚ := ⌊(D:ℚ)*x⌋ / (D:ℚ)

def up (D : ℕ) (x : ℚ) : ℚ := down D x + 1/D

def sqDown (D : ℕ) (x : ℚ) : ℚ :=
  (Nat.sqrt ⌊(D:ℚ)^2*x⌋₊ : ℚ)/D

def sqUp (D : ℕ) (x : ℚ) : ℚ := sqDown D x + 1/D

theorem down_le (hD : 0 < D) (x : ℚ) : down D x ≤ x := by
  rw [down,div_le_iff₀' (by positivity)]
  exact Int.floor_le _

theorem le_up (hD : 0 < D) (x : ℚ) : x ≤ up D x := by
  rw [up,down,← add_div,le_div_iff₀' (by positivity)]
  exact (Int.lt_floor_add_one _).le

theorem sqDown_nonneg (D : ℕ) (x : ℚ) : 0 ≤ sqDown D x := by
  unfold sqDown
  positivity

theorem sqDown_sq (hD : 0 < D) (hx : 0 ≤ x) : sqDown D x ^ 2 ≤ x := by
  let j := ⌊(D:ℚ)^2*x⌋₊
  have g : (Nat.sqrt j : ℚ) ^ 2 ≤ j := by
    rw [pow_two]
    exact_mod_cast Nat.sqrt_le j
  rw [sqDown,div_pow,div_le_iff₀' (by positivity)]
  exact g.trans (Nat.floor_le (mul_nonneg (sq_nonneg _) hx))

theorem sqUp_sq (hD : 0 < D) (hx : 0 ≤ x) : x ≤ sqUp D x ^ 2 := by
  let j := ⌊(D:ℚ)^2*x⌋₊
  have g : (D:ℚ)^2*x < (↑(Nat.sqrt j).succ:ℚ)^2 := by
    rw [← Nat.cast_pow]
    exact (Nat.floor_lt (by positivity)).mp (Nat.lt_succ_sqrt' j)
  rw [sqUp,sqDown,← add_div,div_pow,le_div_iff₀' (by positivity),← Nat.cast_succ]
  exact g.le

theorem sqrt_interval (hD : 0 < D) (hx : 0 ≤ x) :
    (sqDown D x:ℝ) ≤ Real.sqrt (x:ℝ) ∧ Real.sqrt (x:ℝ) ≤ (sqUp D x:ℝ) := by
  have ha := Rat.cast_nonneg (K:=ℝ) |>.mpr (sqDown_nonneg D x)
  have hb : 0 ≤ (sqUp D x:ℝ) :=
    Rat.cast_nonneg.mpr (add_nonneg (sqDown_nonneg D x) (by positivity))
  refine ⟨(Real.le_sqrt ha (Rat.cast_nonneg.mpr hx)).mpr ?_,Real.sqrt_le_iff.mpr ⟨hb,?_⟩⟩
  · rw [← Rat.cast_pow]
    exact Rat.cast_le.mpr (sqDown_sq hD hx)
  rw [← Rat.cast_pow]
  exact Rat.cast_le.mpr (sqUp_sq hD hx)

end Rounding

section Evaluation

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M k : ℕ} {x d a r : ℚ}

variable {b : Box} {j k : ℚ}

def active (x : ℚ) := min 1 (max x 0)
def cut (x : ℚ) := min 1 (max 0 (2-4*x))

def positivePart (q : Bool) (x : ℚ) := if q then max x 0 else x

def shapeBounds (D : ℕ) (d : ℚ) (b : Box) : Box where
  lo := sqDown D (d^2+active b.lo) * cut b.hi
  hi := sqUp D (d^2+active b.hi) * cut b.lo

def speedQ (a j k : ℚ) := a*j/(1+k^2)^2

def slopes (q : Bool) (D : ℕ) (d a r j k : ℚ) (b : Box) : Box :=
  let f := shapeBounds D d b
  ⟨positivePart q (speedQ a j k*f.lo+r),positivePart q (speedQ a k j*f.hi+r)⟩

theorem active_eq (x : ℚ) : (active x:ℝ) = Trigger.active (x:ℝ) := by
  simp only [active,Trigger.active,Rat.cast_min,Rat.cast_max,Rat.cast_one,Rat.cast_zero]

theorem cut_eq (x : ℚ) : (cut x:ℝ) = Trigger.cut (x:ℝ) := by
  simp only [cut,Trigger.cut,Rat.cast_min,Rat.cast_max,Rat.cast_sub,Rat.cast_mul,Rat.cast_one,
    Rat.cast_zero,Rat.cast_ofNat]

theorem positive_eq (q : Bool) (x : ℚ) : (positivePart q x:ℝ) = clip q (x:ℝ) := by
  cases q <;> simp [positivePart,clip]

theorem active_sign (x : ℚ) : 0 ≤ active x := le_min zero_le_one (le_max_right _ _)

theorem root_bracket (hD : 0 < D) (d x : ℚ) :
    (sqDown D (d^2+active x):ℝ) ≤ Trigger.root d x ∧
    Trigger.root d x ≤ (sqUp D (d^2+active x):ℝ) := by
  have g := sqrt_interval hD (add_nonneg (sq_nonneg d) (active_sign x))
  rw [Rat.cast_add,Rat.cast_pow,active_eq] at g
  exact g

theorem shape_bracket (hD : 0 < D) (d : ℚ) (hb : encloses b t) :
    encloses (shapeBounds D d b) (Trigger.shape d t) := by
  have a := root_bracket hD d b.lo
  have c := root_bracket hD d b.hi
  have u := (Trigger.root_mono d hb.2).trans c.2
  simp only [encloses,shapeBounds,Rat.cast_mul,cut_eq,Trigger.shape]
  exact ⟨mul_le_mul (a.1.trans (Trigger.root_mono d hb.1)) (Trigger.cut_step hb.2).1
      (Trigger.cut_bin _).1 (Real.sqrt_nonneg _),
    mul_le_mul u (Trigger.cut_step hb.1).1 (Trigger.cut_bin _).1
      ((Real.sqrt_nonneg _).trans u)⟩

theorem speed_eq (a j k : ℚ) : (speedQ a j k : ℝ) = (a:ℝ)*j/(1+(k:ℝ)^2)^2 := by
  simp only [speedQ,Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_one]

theorem speed_nonneg (ha : 0 ≤ (a:ℝ)) (hj : 0 ≤ (j:ℝ)) (k : ℚ) :
    0 ≤ (speedQ a j k : ℝ) := by rw [speed_eq]; positivity

theorem speed_bracket (ha : 0 ≤ (a:ℝ)) (hj : 0 ≤ (j:ℝ))
    (ht : t ∈ Icc (j:ℝ) (k:ℝ)) :
    (speedQ a j k:ℝ) ≤ 2*(a:ℝ)*speed t ∧ 2*(a:ℝ)*speed t ≤ (speedQ a k j:ℝ) := by
  have m := hj.trans ht.1
  have p {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : (1+x^2)^2 ≤ (1+y^2)^2 :=
    pow_le_pow_left₀ (by positivity) (add_le_add_left (pow_le_pow_left₀ hx h _) _) _
  rw [speed_eq,speed_eq,show 2*(a:ℝ)*speed t = (a:ℝ)*t/(1+t^2)^2 by
    rw [speed]; field_simp; ring]
  exact ⟨(div_le_div_of_nonneg_left (mul_nonneg ha hj) (by positivity)
      (p m ht.2)).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.1 ha)
        (by positivity)),
    (div_le_div_of_nonneg_left (mul_nonneg ha m) (by positivity)
      (p hj ht.1)).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 ha)
        (by positivity))⟩

theorem dynamics_eq (q : Bool) (d a r : ℚ) (t z : ℝ) :
    dynamics q d a r t z = clip q (2*(a:ℝ)*speed t*Trigger.shape d z + r) := by
  rw [dynamics,source,flow]
  congr 1
  ring

theorem slopes_bound (q : Bool) (hD : 0 < D) (d r : ℚ)
    (ha : 0 ≤ (a:ℝ)) (hj : 0 ≤ (j:ℝ)) (ht : t ∈ Icc (j:ℝ) (k:ℝ))
    {z : ℝ} (hb : encloses b z) :
    encloses (slopes q D d a r j k b) (dynamics q d a r t z) := by
  have s := speed_bracket ha hj ht
  have g := shape_bracket hD d hb
  have m : 0 ≤ Trigger.shape d z := mul_nonneg (Real.sqrt_nonneg _) (Trigger.cut_bin _).1
  have n := speed_nonneg ha hj k
  simp only [encloses,slopes,positive_eq,Rat.cast_add,Rat.cast_mul,dynamics_eq]
  refine ⟨clip_mono q (add_le_add_right ?_ _),clip_mono q (add_le_add_right ?_ _)⟩
  · exact (mul_le_mul_of_nonneg_left g.1 n).trans (mul_le_mul_of_nonneg_right s.1 m)
  exact mul_le_mul s.2 g.2 m ((n.trans s.1).trans s.2)

end Evaluation

section Segment

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M : ℕ} {x d a r : ℚ}

variable {b : Box} {j k : ℚ}

theorem derivative_lower {f g : ℝ → ℝ} (h : s ≤ t)
    (d : ∀ z ∈ Icc s t, HasDerivAt f (g z) z) (e : ∀ z ∈ Icc s t, l ≤ g z) :
    f s+(t-s)*l ≤ f t := by
  have k (z) (hz : z ∈ Icc s t) := (d z hz).sub ((hasDerivAt_id' z).mul_const l)
  have m : MonotoneOn (fun z => f z-z*l) (Icc s t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun _ hz => (k _ hz).continuousAt.continuousWithinAt)
      (fun _ hz => (k _ (interior_subset hz)).hasDerivWithinAt)
      (fun _ hz => by rw [one_mul]; exact sub_nonneg.mpr (e _ (interior_subset hz)))
  have a := m (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  dsimp only at a
  linarith only [a]

theorem derivative_upper {f g : ℝ → ℝ} (h : s ≤ t)
    (d : ∀ z ∈ Icc s t, HasDerivAt f (g z) z) (e : ∀ z ∈ Icc s t, g z ≤ u) :
    f t ≤ f s+(t-s)*u := by
  have k := derivative_lower (f:=fun z => -f z) (l := -u) h
    (fun z hz => (d z hz).neg) (fun z hz => neg_le_neg (e z hz))
  dsimp only at k
  linarith only [k]

/-- A first enclosure for the whole step. The forward restriction
eliminates any displacement below its initial lower endpoint. -/
def widen (q : Bool) (a r j k : ℚ) (b : Box) : Box where
  lo := b.lo + (k-j) * min 0 (positivePart q r)
  hi := b.hi + (k-j) * max 0 (positivePart q (speedQ a k j*(9/16)+r))

theorem crude (q : Bool) (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4))
    (ha : (a:ℝ) ∈ Icc (0:ℝ) 1) (hj : 0 ≤ (j:ℝ)) (hk : (k:ℝ) ≤ 1)
    (ht : t ∈ Icc (j:ℝ) (k:ℝ)) (r : ℚ) (z : ℝ) :
    (positivePart q r : ℝ) ≤ dynamics q d a r t z ∧
    dynamics q d a r t z ≤ (positivePart q (speedQ a k j*(9/16)+r):ℝ) := by
  constructor
  · rw [positive_eq,dynamics]
    exact clip_mono q (le_add_of_nonneg_left
      (source_nonneg hd ha ⟨hj.trans ht.1,ht.2.trans hk⟩ z))
  rw [positive_eq,dynamics_eq,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,
    Rat.cast_ofNat]
  exact clip_mono q (add_le_add_right (mul_le_mul (speed_bracket ha.1 hj ht).2
    (shape_bound hd z) (shape_range hd z).1
    (speed_nonneg ha.1 (hj.trans (ht.1.trans ht.2)) _)) _)

theorem segment (q : Bool) (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4))
    (ha : (a:ℝ) ∈ Icc (0:ℝ) 1) (hj : 0 ≤ (j:ℝ)) (hk : (k:ℝ) ≤ 1)
    (ht : t ∈ Icc (j:ℝ) (k:ℝ)) (hb : encloses b (profile q d a r j)) :
    encloses (widen q a r j k b) (profile q d a r t) := by
  have i : Icc (j:ℝ) t ⊆ Icc (j:ℝ) (k:ℝ) := Icc_subset_Icc_right ht.2
  have n : Icc (j:ℝ) t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hj (ht.2.trans hk)
  have v (s) (hs : s ∈ Icc (j:ℝ) t) := (profile_law q hd ha r).rate s (n hs)
  have g (s) (hs : s ∈ Icc (j:ℝ) t) := crude q hd ha hj hk (i hs) r (profile q d a r s)
  simp only [encloses,widen,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_max,Rat.cast_min,
    Rat.cast_zero]
  constructor
  · apply le_trans _ (derivative_lower ht.1 v (fun s hs =>
      (min_le_right (0:ℝ) _).trans (g s hs).1))
    exact add_le_add hb.1 (mul_le_mul_of_nonpos_right
      (sub_le_sub_right ht.2 _) (min_le_left _ _))
  apply le_trans (derivative_upper ht.1 v (fun s hs =>
    (g s hs).2.trans (le_max_right (0:ℝ) _)))
  exact add_le_add hb.2 (mul_le_mul_of_nonneg_right
    (sub_le_sub_right ht.2 _) (le_max_left _ _))

end Segment

section Stepper

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M : ℕ} {x d a r : ℚ}

variable {b : Box} {j k : ℚ}

/-- One interval Euler step. The derivative interval is computed over
the entire widened state and time interval before outward rounding. -/
def step (q : Bool) (D : ℕ) (d a r j k : ℚ) (b : Box) : Box :=
  let v := slopes q D d a r j k (widen q a r j k b)
  ⟨down D (b.lo+(k-j)*v.lo), up D (b.hi+(k-j)*v.hi)⟩

theorem step_encloses (q : Bool) (hD : 0 < D)
    (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (ha : (a:ℝ) ∈ Icc (0:ℝ) 1)
    (hj : 0 ≤ (j:ℝ)) (hk : (k:ℝ) ≤ 1) (h : (j:ℝ) ≤ k)
    (hb : encloses b (profile q d a r j)) :
    encloses (step q D d a r j k b) (profile q d a r k) := by
  let v := slopes q D d a r j k (widen q a r j k b)
  have i := Icc_subset_Icc hj hk
  have e (s) (hs : s ∈ Icc (j:ℝ) (k:ℝ)) :=
    slopes_bound q hD d r ha.1 hj hs (segment q hd ha hj hk hs hb)
  have m (s) (hs : s ∈ Icc (j:ℝ) (k:ℝ)) := (profile_law q hd ha r).rate s (i hs)
  refine ⟨(Rat.cast_le.mpr (down_le hD (b.lo+(k-j)*v.lo))).trans ?_,
    le_trans ?_ (Rat.cast_le.mpr (le_up hD (b.hi+(k-j)*v.hi)))⟩
  · rw [Rat.cast_add,Rat.cast_mul,Rat.cast_sub]
    exact (add_le_add_right hb.1 _).trans (derivative_lower h m (fun _ hs => (e _ hs).1))
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_sub]
  exact (derivative_upper h m (fun _ hs => (e _ hs).2)).trans (add_le_add_right hb.2 _)

def node (N i : ℕ) : ℚ := (i:ℚ)/N

theorem node_cast (N i : ℕ) : (node N i : ℝ) = (i:ℝ)/N := by
  rw [node,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]

theorem node_box (hN : 0 < N) {i : ℕ} (hi : i ≤ N) : (node N i:ℝ) ∈ Icc (0:ℝ) 1 := by
  rw [node_cast]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hi)⟩

theorem node_order (N i : ℕ) : (node N i:ℝ) ≤ node N (i+1) := by
  rw [node_cast,node_cast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (by positivity)

def evolve (q : Bool) (D N : ℕ) (d a r : ℚ) : ℕ → Box
  | 0 => ⟨0,0⟩
  | i+1 => step q D d a r (node N i) (node N (i+1)) (evolve q D N d a r i)

theorem evolve_encloses (q : Bool) (hD : 0 < D) (hN : 0 < N)
    (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (ha : (a:ℝ) ∈ Icc (0:ℝ) 1)
    (r : ℚ) {i : ℕ} (hi : i ≤ N) :
    encloses (evolve q D N d a r i) (profile q d a r (node N i)) := by
  induction i with
  | zero => simp [evolve,encloses,node,(profile_law q hd ha r).zero]
  | succ i ih =>
    have k := (Nat.le_succ i).trans hi
    exact step_encloses q hD hd ha (node_box hN k).1 (node_box hN hi).2
      (node_order N i) (ih k)

theorem terminal_encloses (q : Bool) (hD : 0 < D) (hN : 0 < N)
    (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (ha : (a:ℝ) ∈ Icc (0:ℝ) 1) (r : ℚ) :
    encloses (evolve q D N d a r N) (profile q d a r 1) := by
  have k := evolve_encloses q hD hN hd ha r (le_refl N)
  rwa [node_cast,div_self (by positivity : (N:ℝ) ≠ 0)] at k

end Stepper

section NodeBound

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M k : ℕ} {x d a r : ℚ}

def exactQ (d a : ℚ) := d*a/4+a^2/64

def trim (q : Bool) (x : ℚ) := if q then min (1/4) x else x

def nodeBox (q : Bool) (D N : ℕ) (d r a : ℚ) : Box :=
  let y := evolve false D N d a r N
  let z := evolve q D N d a (-r) N
  let x := exactQ d a
  ⟨max (trim q y.lo-x) (x-z.hi), max (trim q y.hi-x) (x-z.lo)⟩

theorem target_eq (ha : 0 ≤ α) (δ : ℝ) : target δ α 1 = δ*α/4+α^2/64 := by
  rw [target,amplitude_one,lift_nonneg δ (mul_nonneg ha (by norm_num))]
  ring

theorem exactQ_eq (ha : 0 ≤ (a:ℝ)) (d : ℚ) : (exactQ d a:ℝ) = target d a 1 := by
  rw [target_eq ha]
  simp only [exactQ,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow]

theorem trim_eq (q : Bool) (x : ℚ) : (trim q x:ℝ) =
    if q then min (1/4:ℝ) (x:ℝ) else (x:ℝ) := by
  cases q <;> simp [trim]

theorem trim_mono (q : Bool) :
    Monotone (fun z : ℝ => if q then min (1/4) z else z) := by
  intro z y h
  cases q
  · exact h
  exact min_le_min le_rfl h

theorem node_encloses (q : Bool) (hD : 0 < D) (hN : 0 < N)
    (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (ha : (a:ℝ) ∈ Icc (0:ℝ) 1) (r : ℚ) :
    encloses (nodeBox q D N d r a) (deviation q d r a) := by
  have y := terminal_encloses false hD hN hd ha r
  have z := terminal_encloses q hD hN hd ha (-r)
  rw [Rat.cast_neg] at z
  simp only [nodeBox,encloses,deviation,Rat.cast_max,Rat.cast_sub,trim_eq,exactQ_eq ha.1]
  exact ⟨max_le_max (sub_le_sub_right (trim_mono q y.1) _) (sub_le_sub_left z.2 _),
    max_le_max (sub_le_sub_right (trim_mono q y.2) _) (sub_le_sub_left z.1 _)⟩

/-- The comparison is in the label parameter. It does not require
monotonicity of the shape in the transferred amount. -/
theorem ordered (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (hb : β ∈ Icc (0:ℝ) 1) (hle : α ≤ β) (σ : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    profile q δ α σ t ≤ profile q δ β σ t := by
  have f := profile_law q hd ha σ
  have g := profile_law q hd hb σ
  refine comparison q hd ha σ f.rate g.rate (fun _ _ => le_rfl) ?_
    (f.zero.trans g.zero.symm).le ht
  intro s hs
  have h : 0 ≤ flow δ 0 s (profile q δ β σ s) :=
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two (speed_range hs).1)
      (shape_range hd _).1) le_rfl
  exact clip_mono q (add_le_add_right (mul_le_mul_of_nonneg_right hle h) _)

theorem target_variation (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (hb : β ∈ Icc (0:ℝ) 1) (hle : α ≤ β) :
    target δ β 1 - target δ α 1 ≤ (3/32)*(β-α) := by
  rw [target_eq hb.1,target_eq ha.1]
  have k : δ/4+(α+β)/64 ≤ 3/32 := by linarith only [hd.2,ha.2,hb.2]
  linarith only [mul_le_mul_of_nonneg_right k (sub_nonneg.mpr hle)]

theorem between_nodes (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (ha : α ∈ Icc (0:ℝ) 1) (hb : β ∈ Icc (0:ℝ) 1)
    {z : ℝ} (hz : z ∈ Icc α β) (ε : ℝ) :
    deviation q δ ε z ≤ max (deviation q δ ε α) (deviation q δ ε β) + (3/32)*(β-α) := by
  have g : z ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans hz.1,hz.2.trans hb.2⟩
  have k : top q δ ε z ≤ top q δ ε β :=
    trim_mono q (ordered false hd g hb hz.2 ε end_time)
  have m : bottom q δ ε α ≤ bottom q δ ε z := ordered q hd ha g hz.1 _ end_time
  have a : target δ α 1-bottom q δ ε α ≤ deviation q δ ε α := le_max_right _ _
  have b : top q δ ε β-target δ β 1 ≤ deviation q δ ε β := le_max_left _ _
  apply max_le
  · apply le_trans _ (add_le_add_right (le_max_right _ _) _)
    linarith only [k,b,target_variation hd g hb hz.2,hz.1]
  apply le_trans _ (add_le_add_right (le_max_left _ _) _)
  linarith only [m,a,target_variation hd ha g hz.1,hz.2]

end NodeBound

section Grid

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M k : ℕ} {x d a r : ℚ}

/-- Both endpoints are evaluated together at each label. -/
def join (b c : Box) : Box := ⟨max b.lo c.lo,max b.hi c.hi⟩

def sweep (f : ℕ → Box) : ℕ → Box
  | 0 => f 0
  | i+1 => join (sweep f i) (f (i+1))

def scan (q : Bool) (D N M : ℕ) (d r : ℚ) :=
  sweep (fun i => nodeBox q D N d r (node M i)) M

def margin (M : ℕ) : ℚ := (3/32)*(1/(M:ℚ))

/-- The interval returned for the least uniform radius. -/
def certify (q : Bool) (D N M : ℕ) (d r : ℚ) : Box :=
  let g := scan q D N M d r
  ⟨g.lo,g.hi+margin M⟩

theorem sweep_lo (f : ℕ → Box) (n : ℕ) {x : ℝ}
    (h : ∀ i ≤ n, ((f i).lo:ℝ) ≤ x) : ((sweep f n).lo:ℝ) ≤ x := by
  induction n with
  | zero => exact h _ le_rfl
  | succ i ih =>
    rw [sweep,join,Rat.cast_max]
    exact max_le (ih (fun j hj => h _ (hj.trans (Nat.le_succ i)))) (h _ le_rfl)

theorem sweep_hi (f : ℕ → Box) {i n : ℕ} (h : i ≤ n) :
    ((f i).hi:ℝ) ≤ (sweep f n).hi := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero h,sweep]
  | succ n ih =>
    rw [sweep,join,Rat.cast_max]
    rcases Nat.eq_or_lt_of_le h with e|e
    · exact e ▸ le_max_right _ _
    exact (ih (Nat.le_of_lt_succ e)).trans (le_max_left _ _)

theorem covers (hM : 0 < M) (ha : α ∈ Icc (0:ℝ) 1) :
    ∃ i ≤ M, ∃ j ≤ M, α ∈ Icc (node M i:ℝ) (node M j:ℝ) ∧
      (node M j:ℝ) - node M i ≤ 1/(M:ℝ) := by
  let i := ⌊α*(M:ℝ)⌋₊
  let j := min M (i+1)
  have p : 0 < (M:ℝ) := by exact_mod_cast hM
  have u := mul_le_of_le_one_left p.le ha.2
  have hi : i ≤ M := (Nat.floor_mono u).trans_eq (Nat.floor_natCast _)
  have hj : j ≤ M := min_le_left _ _
  refine ⟨i,hi,j,hj,?_,?_⟩
  · rw [node_cast,node_cast]
    refine ⟨(div_le_iff₀ p).mpr (Nat.floor_le (mul_nonneg ha.1 p.le)),(le_div_iff₀ p).mpr ?_⟩
    rw [show j = min M (i+1) from rfl,Nat.cast_min,Nat.cast_add,Nat.cast_one]
    exact le_min u (Nat.lt_floor_add_one _).le
  rw [node_cast,node_cast,← sub_div]
  apply div_le_div_of_nonneg_right _ p.le
  rw [sub_le_iff_le_add',← Nat.cast_one,← Nat.cast_add]
  exact_mod_cast (show j ≤ i+1 from min_le_right _ _)

theorem scan_lo (q : Bool) (hD : 0 < D) (hN : 0 < N) (hM : 0 < M)
    (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (r : ℚ) :
    ((scan q D N M d r).lo:ℝ) ≤ radius q d r := by
  apply sweep_lo
  intro i hi
  have k := node_box hM hi
  exact (node_encloses q hD hN hd k r).1.trans
    ((radius_max q hd r).2 (mem_image_of_mem _ k))

theorem scan_hi (q : Bool) (hD : 0 < D) (hN : 0 < N) (hM : 0 < M)
    (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (r : ℚ) (hi : k ≤ M) :
    deviation q d r (node M k) ≤ ((scan q D N M d r).hi:ℝ) :=
  (node_encloses q hD hN hd (node_box hM hi) r).2.trans
    (sweep_hi (fun i => nodeBox q D N d r (node M i)) hi)

/-- The label discretization adds at most 3/(32M), independently
of the regularization and of the tolerance. -/
theorem certified (q : Bool) (hD : 0 < D) (hN : 0 < N) (hM : 0 < M)
    (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (r : ℚ) :
    encloses (certify q D N M d r) (radius q d r) := by
  refine ⟨scan_lo q hD hN hM hd r,?_⟩
  rw [certify,Rat.cast_add,margin,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat,
    Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  apply (radius_iff q hd _ _).mpr
  intro z hz
  obtain ⟨i,hi,j,hj,h,k⟩ := covers hM hz
  exact (between_nodes q hd (node_box hM hi) (node_box hM hj) h r).trans
    (add_le_add (max_le (scan_hi q hD hN hM hd r hi) (scan_hi q hD hN hM hd r hj))
      (mul_le_mul_of_nonneg_left k (by norm_num)))

end Grid

section SpeedWidth

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M : ℕ} {x d a r : ℚ}

variable {b : Box} {j k : ℚ}

def sensitivity (d : ℝ) := 1/(2*d)+8

def localError (d r : ℝ) := sensitivity d * (1+2*|r|)+9

theorem sensitivity_pos (hd : 0 < δ) : 0 < sensitivity δ := by
  unfold sensitivity
  positivity

theorem local_pos (hd : 0 < δ) (r : ℝ) : 0 < localError δ r :=
  add_pos (mul_pos (sensitivity_pos hd) (by positivity)) (by norm_num)

theorem denominator_gap (hj : 0 ≤ s) (hk : t ≤ 1) (h : s ≤ t) :
    (1+t^2)^2 - (1+s^2)^2 ≤ 8*(t-s) := by
  have m := hj.trans h
  have g : s+t ≤ 2 := by linarith only [h,hk]
  have r : 2+s^2+t^2 ≤ 4 := by
    linarith only [pow_le_one₀ hj (h.trans hk) (n:=2),pow_le_one₀ m hk (n:=2)]
  have q := mul_le_mul g r (by positivity) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right q (sub_nonneg.mpr h)]

theorem speed_unit (ha : (a:ℝ) ∈ Icc (0:ℝ) 1)
    (hj : 0 ≤ (j:ℝ)) (hk : (k:ℝ) ≤ 1) (h : (j:ℝ) ≤ k) : (speedQ a k j:ℝ) ≤ 1 := by
  rw [speed_eq,div_le_one (by positivity)]
  exact ((mul_le_of_le_one_left (hj.trans h) ha.2).trans hk).trans
    (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))

theorem speed_width (ha : (a:ℝ) ∈ Icc (0:ℝ) 1)
    (hj : 0 ≤ (j:ℝ)) (hk : (k:ℝ) ≤ 1) (h : (j:ℝ) ≤ k) :
    (speedQ a k j:ℝ) - speedQ a j k ≤ 9*((k:ℝ)-j) := by
  let x := (1+(j:ℝ)^2)^2
  let y := (1+(k:ℝ)^2)^2
  have a₁ : 1 ≤ x := one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))
  have b₁ : 1 ≤ y := one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))
  have a₀ := zero_lt_one.trans_le a₁
  have b₀ := zero_lt_one.trans_le b₁
  have k₁ : x ≤ y := pow_le_pow_left₀ (by positivity)
    (add_le_add_left (pow_le_pow_left₀ hj h _) _) _
  have g : (a:ℝ)*k/x - a*j/y = a*(k-j)/x+(a*j/y)*(y-x)/x := by
    field_simp
    ring
  rw [speed_eq,speed_eq,g]
  have s := div_le_self (mul_nonneg ha.1 (sub_nonneg.mpr h)) a₁
  have u := mul_le_of_le_one_left (sub_nonneg.mpr h) ha.2
  have w : (a:ℝ)*j/y ≤ 1 := ((div_le_self (mul_nonneg ha.1 hj) b₁).trans
    (mul_le_of_le_one_left hj ha.2)).trans (h.trans hk)
  have z := div_le_self
    (mul_nonneg (div_nonneg (mul_nonneg ha.1 hj) b₀.le) (sub_nonneg.mpr k₁)) a₁
  have t := mul_le_of_le_one_left (sub_nonneg.mpr k₁) w
  have b : y-x ≤ 8*((k:ℝ)-j) := denominator_gap hj hk h
  linarith only [s,u,z,t,b]

theorem widen_width (q : Bool) (ha : (a:ℝ) ∈ Icc (0:ℝ) 1)
    (hj : 0 ≤ (j:ℝ)) (hk : (k:ℝ) ≤ 1) (h : (j:ℝ) ≤ k) (r : ℚ) (b : Box) :
    (width (widen q a r j k b):ℝ) ≤ width b + ((k:ℝ)-j)*(1+2*|(r:ℝ)|) := by
  have m : -|(r:ℝ)| ≤ min 0 (clip q (r:ℝ)) := by
    apply le_min (neg_nonpos.mpr (abs_nonneg _))
    cases q
    · exact neg_abs_le _
    exact (neg_abs_le _).trans (le_max_left _ _)
  have k₀ : 0 ≤ 1+|(r:ℝ)| := by positivity
  have g : (speedQ a k j:ℝ)*(9/16)+r ≤ 1+|(r:ℝ)| := by
    linarith only [speed_unit ha hj hk h,le_abs_self (r:ℝ)]
  have n : max 0 (clip q ((speedQ a k j:ℝ)*(9/16)+r)) ≤ 1+|(r:ℝ)| := by
    apply max_le k₀
    cases q
    · exact g
    exact max_le g k₀
  simp only [width,widen,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_min,
    Rat.cast_max,positive_eq,Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left m (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_left n (sub_nonneg.mpr h)]

end SpeedWidth

section ShapeWidth

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M : ℕ} {x d a r : ℚ}

variable {b : Box} {j k : ℚ}

theorem root_width (hd : 0 < δ) (h : l ≤ u) :
    Trigger.root δ u - Trigger.root δ l ≤ 1/(2*δ)*(u-l) := by
  have d := Trigger.root_lower hd.le
  have k := mul_le_mul_of_nonneg_left
    (show 2*δ ≤ Trigger.root δ u + Trigger.root δ l by linarith only [d u,d l])
    (sub_nonneg.mpr (Trigger.root_mono δ h))
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  exact k.trans (Trigger.root_increment δ h)

theorem root_bound (hd : δ ∈ Ioc (0:ℝ) (1/4)) (z : ℝ) : Trigger.root δ z ≤ 2 := by
  have k : Trigger.active z ≤ 1 := min_le_left _ _
  exact Real.sqrt_le_iff.mpr
    ⟨by norm_num,by linarith only [k,pow_le_pow_left₀ hd.1.le hd.2 2]⟩

theorem root_margin (hD : 0 < D) (d x : ℚ) :
    Trigger.root d x - 1/(D:ℝ) ≤ (sqDown D (d^2+active x):ℝ) ∧
    (sqUp D (d^2+active x):ℝ) ≤ Trigger.root d x + 1/(D:ℝ) := by
  have k := root_bracket hD d x
  have e : (sqUp D (d^2+active x):ℝ) = (sqDown D (d^2+active x):ℝ) + 1/(D:ℝ) := by
    rw [sqUp,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  constructor <;> linarith only [e,k.1,k.2]

theorem shape_width (hD : 0 < D) (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4))
    (hb : (b.lo:ℝ) ≤ b.hi) :
    (width (shapeBounds D d b):ℝ) ≤ sensitivity d * width b + 2/D := by
  have m := mul_le_mul_of_nonneg_right (root_margin hD d b.hi).2
    (Trigger.cut_bin (b.lo:ℝ)).1
  have n := mul_le_mul_of_nonneg_right (root_margin hD d b.lo).1
    (Trigger.cut_bin (b.hi:ℝ)).1
  have f := mul_le_of_le_one_right
    (sub_nonneg.mpr (Trigger.root_mono d hb)) (Trigger.cut_bin (b.lo:ℝ)).2
  have g := mul_le_mul (root_bound hd b.lo) (Trigger.cut_step hb).2
    (sub_nonneg.mpr (Trigger.cut_step hb).1) (by norm_num)
  have k := mul_le_of_le_one_right (show 0 ≤ 1/(D:ℝ) by positivity)
    (Trigger.cut_bin (b.lo:ℝ)).2
  have z := mul_le_of_le_one_right (show 0 ≤ 1/(D:ℝ) by positivity)
    (Trigger.cut_bin (b.hi:ℝ)).2
  simp only [width,shapeBounds,sensitivity,Rat.cast_mul,Rat.cast_sub,cut_eq]
  rw [show 2/(D:ℝ) = 1/D+1/D by ring]
  linarith only [m,n,f,g,k,z,root_width hd.1 hb]

theorem up_slope_width (hD : 0 < D) (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4))
    (ha : (a:ℝ) ∈ Icc (0:ℝ) 1) (hj : 0 ≤ (j:ℝ)) (hk : (k:ℝ) ≤ 1)
    (h : (j:ℝ) ≤ k) (hb : (b.lo:ℝ) ≤ b.hi) :
    (speedQ a k j:ℝ) * (shapeBounds D d b).hi - speedQ a j k * (shapeBounds D d b).lo ≤
      sensitivity d * width b + 2/D + 9*((k:ℝ)-j) := by
  have f := shape_bracket hD d (show encloses b (b.lo:ℝ) from ⟨le_rfl,hb⟩)
  have n := mul_le_of_le_one_left (sub_nonneg.mpr (f.1.trans f.2))
    (speed_unit ha hj hk h)
  have v := speed_bracket ha.1 hj (show (j:ℝ) ∈ Icc (j:ℝ) (k:ℝ) from ⟨le_rfl,h⟩)
  have g := mul_le_of_le_one_right (sub_nonneg.mpr (v.1.trans v.2))
    (f.1.trans ((shape_bound hd _).trans (by norm_num)))
  have z := shape_width hD hd hb
  rw [width,Rat.cast_sub] at z
  linarith only [g,n,z,speed_width ha hj hk h]

theorem slope_width (q : Bool) (hD : 0 < D) (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4))
    (ha : (a:ℝ) ∈ Icc (0:ℝ) 1) (hj : 0 ≤ (j:ℝ)) (hk : (k:ℝ) ≤ 1)
    (h : (j:ℝ) ≤ k) (hb : (b.lo:ℝ) ≤ b.hi) (r : ℚ) :
    (width (slopes q D d a r j k b):ℝ) ≤
      sensitivity d * width b + 2/D + 9*((k:ℝ)-j) := by
  have m := up_slope_width hD hd ha hj hk h hb
  have y : 0 ≤ (width b:ℝ) := by rw [width,Rat.cast_sub]; exact sub_nonneg.mpr hb
  have z := sensitivity_pos hd.1
  have g := sub_nonneg.mpr h
  simp only [width,slopes,Rat.cast_sub,positive_eq,Rat.cast_add,Rat.cast_mul] at ⊢
  rw [width,Rat.cast_sub] at m y
  cases q
  · simp only [clip,Bool.false_eq_true,if_false,add_sub_add_right_eq_sub]
    exact m
  apply le_trans (max_sub_max_le_max _ _ _ _)
  rw [add_sub_add_right_eq_sub,sub_self]
  exact max_le m (by positivity)

end ShapeWidth

section WidthStep

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M : ℕ} {x d a r : ℚ}

variable {b : Box} {j k : ℚ}

theorem rounding_width (hD : 0 < D) (x y : ℚ) :
    (up D y:ℝ) - down D x ≤ (y:ℝ)-x+2/D := by
  have m := Rat.cast_le (K:=ℝ) |>.mpr (le_up hD x)
  have n := Rat.cast_le (K:=ℝ) |>.mpr (down_le hD y)
  rw [up,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] at m ⊢
  rw [show 2/(D:ℝ) = 1/D+1/D by ring]
  linarith only [m,n]

theorem step_margin (q : Bool) (hD : 0 < D) (d a r j k : ℚ) (b : Box) :
    (width (step q D d a r j k b):ℝ) ≤
      width b + ((k:ℝ)-j)*width (slopes q D d a r j k (widen q a r j k b)) + 2/D := by
  rw [width,Rat.cast_sub]
  refine le_trans (rounding_width hD _ _) (le_of_eq ?_)
  simp only [width,Rat.cast_sub,Rat.cast_add,Rat.cast_mul]
  ring

theorem step_width (q : Bool) (hD : 0 < D)
    (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (ha : (a:ℝ) ∈ Icc (0:ℝ) 1)
    (hj : 0 ≤ (j:ℝ)) (hk : (k:ℝ) ≤ 1) (h : (j:ℝ) ≤ k)
    (hb : encloses b (profile q d a r j)) :
    (width (step q D d a r j k b):ℝ) ≤
      (1+sensitivity d*((k:ℝ)-j))*width b + (((k:ℝ)-j)^2*localError d r + 4/D) := by
  have w := segment q hd ha hj hk (left_mem_Icc.mpr h) hb
  have v := slope_width q hD hd ha hj hk h (w.1.trans w.2) r
  have k₁ := mul_le_mul_of_nonneg_left (widen_width q ha hj hk h r b)
    (sensitivity_pos hd.1).le
  have h₁ : (k:ℝ)-j ≤ 1 := by linarith only [hj,hk]
  have e := mul_le_of_le_one_left (show 0 ≤ 2/(D:ℝ) by positivity) h₁
  have m := sub_nonneg.mpr h
  refine le_trans (step_margin q hD d a r j k b) ?_
  rw [localError,show 4/(D:ℝ) = 2/D+2/D by ring]
  linarith only [mul_le_mul_of_nonneg_left v m,mul_le_mul_of_nonneg_left k₁ m,e]

def allowance (δ σ : ℝ) (D N : ℕ) :=
  (1/(N:ℝ))^2 * localError δ σ + 4/(D:ℝ)

def globalError (δ σ : ℝ) (D N : ℕ) := Real.exp (sensitivity δ) * N * allowance δ σ D N

theorem allowance_nonneg (hd : 0 < δ) (r : ℝ) (D N : ℕ) :
    0 ≤ allowance δ r D N := by
  have k := local_pos hd r
  unfold allowance
  positivity

theorem node_step (N i : ℕ) : (node N (i+1):ℝ)-node N i = 1/(N:ℝ) := by
  rw [node_cast,node_cast,Nat.cast_add,Nat.cast_one,← sub_div,add_sub_cancel_left]

theorem grow (C s h j e : ℝ) (hc : 0 ≤ C) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (hj : 0 ≤ j) (he : 0 ≤ e) :
    (1+C*h)*(Real.exp (C*s)*j*e)+e ≤ Real.exp (C*(s+h))*(j+1)*e := by
  have g : 1 + C*h ≤ Real.exp (C*h) := by rw [add_comm]; exact Real.add_one_le_exp _
  have m : 1 ≤ Real.exp (C*(s+h)) := Real.one_le_exp (by positivity)
  have r := mul_le_mul_of_nonneg_right g
    (show 0 ≤ Real.exp (C*s)*j*e by positivity)
  have n := mul_le_mul_of_nonneg_right m he
  rw [mul_add C s h,Real.exp_add] at n ⊢
  linarith only [r,n]

theorem evolve_width (q : Bool) (hD : 0 < D) (hN : 0 < N)
    (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (ha : (a:ℝ) ∈ Icc (0:ℝ) 1)
    (r : ℚ) {i : ℕ} (hi : i ≤ N) :
    (width (evolve q D N d a r i):ℝ) ≤
      Real.exp (sensitivity d * node N i) * i * allowance d r D N := by
  induction i with
  | zero => simp [evolve,width]
  | succ i ih =>
    have k := (Nat.le_succ i).trans hi
    have z := node_box hN k
    have m := step_width q hD hd ha z.1 (node_box hN hi).2 (node_order N i)
      (evolve_encloses q hD hN hd ha r k)
    have f := node_step N i
    rw [f] at m
    have l := sensitivity_pos hd.1
    rw [evolve,Nat.cast_succ,show (node N i.succ:ℝ) = node N i+1/(N:ℝ)
      by linarith only [f]]
    refine m.trans ((add_le_add_right
      (mul_le_mul_of_nonneg_left (ih k) (by positivity)) _).trans ?_)
    exact grow _ _ _ _ _ l.le z.1 (by positivity) (by positivity)
      (allowance_nonneg hd.1 _ _ _)

theorem terminal_width (q : Bool) (hD : 0 < D) (hN : 0 < N)
    (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (ha : (a:ℝ) ∈ Icc (0:ℝ) 1) (r : ℚ) :
    (width (evolve q D N d a r N):ℝ) ≤ globalError d r D N := by
  have k := evolve_width q hD hN hd ha r (le_refl N)
  rwa [node_cast,div_self (by positivity : (N:ℝ) ≠ 0),mul_one] at k

end WidthStep

section Accuracy

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M k : ℕ} {x d a r : ℚ}

theorem max_diff {x y u v k : ℝ} (h : x-u ≤ k) (g : y-v ≤ k) :
    max x y - max u v ≤ k :=
  (max_sub_max_le_max _ _ _ _).trans (max_le h g)

theorem trim_diff (q : Bool) {x y : ℚ} {l : ℝ} (h : (x:ℝ)-y ≤ l) (hl : 0 ≤ l) :
    (trim q x:ℝ) - trim q y ≤ l := by
  cases q
  · exact h
  simp only [trim,if_true,Rat.cast_min]
  rcases le_total ((1/4:ℚ):ℝ) (y:ℝ) with a|a
  · rw [min_eq_left a]
    exact (sub_nonpos.mpr (min_le_left _ _)).trans hl
  rw [min_eq_right a]
  exact (sub_le_sub_right (min_le_right _ _) _).trans h

theorem node_width (q : Bool) (hD : 0 < D) (hN : 0 < N)
    (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (ha : (a:ℝ) ∈ Icc (0:ℝ) 1) (r : ℚ) :
    (width (nodeBox q D N d r a):ℝ) ≤ globalError d r D N := by
  have h := terminal_width false hD hN hd ha r
  have k := terminal_width q hD hN hd ha (-r)
  rw [width,Rat.cast_sub] at h k
  rw [show globalError d ((-r:ℚ):ℝ) D N = globalError d r D N by
    rw [Rat.cast_neg,globalError,globalError,allowance,allowance,localError,localError,abs_neg]]
    at k
  have m : 0 ≤ globalError d r D N :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))
      (allowance_nonneg hd.1 _ _ _)
  simp only [width,nodeBox,Rat.cast_sub,Rat.cast_max]
  apply max_diff
  · rw [sub_sub_sub_cancel_right]
    exact trim_diff q h m
  rw [sub_sub_sub_cancel_left]
  exact k

theorem sweep_width (f : ℕ → Box) (n : ℕ) {x : ℝ}
    (h : ∀ i ≤ n, (width (f i):ℝ) ≤ x) : (width (sweep f n):ℝ) ≤ x := by
  induction n with
  | zero => exact h _ le_rfl
  | succ i ih =>
    have a := ih (fun j hj => h _ (hj.trans (Nat.le_succ i)))
    have b := h _ le_rfl
    rw [width,Rat.cast_sub] at a b
    rw [width,sweep,join,Rat.cast_sub,Rat.cast_max,Rat.cast_max]
    exact max_diff a b

theorem certified_width (q : Bool) (hD : 0 < D) (hN : 0 < N) (hM : 0 < M)
    (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (r : ℚ) :
    (width (certify q D N M d r):ℝ) ≤ globalError d r D N + (3/32)*(1/(M:ℝ)) := by
  have k : (width (scan q D N M d r):ℝ) ≤ globalError d r D N :=
    sweep_width _ _ (fun _ hi => node_width q hD hN hd (node_box hM hi) r)
  rw [width,Rat.cast_sub] at k
  rw [width,certify,margin,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,
    Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  linarith only [k]

/-- A proof of convergence. The executable interval uses its computed
width, so the exponential in this coarse a priori estimate never needs
to be evaluated. -/
def coefficient (d r : ℝ) := Real.exp (sensitivity d) * (localError d r + 4) + 3/32

theorem diagonal_width (q : Bool) (hN : 0 < N)
    (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (r : ℚ) :
    (width (certify q (N^2) N N d r):ℝ) ≤ coefficient d r / N := by
  refine (certified_width q (pow_pos hN 2) hN hN hd r).trans_eq ?_
  rw [globalError,allowance,coefficient,Nat.cast_pow]
  have hn : 0 < (N:ℝ) := by positivity
  field_simp
  ring

theorem arbitrarily_narrow (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (r : ℚ) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ N ≥ n, ∀ q : Bool,
      (width (certify q (N^2) N N d r):ℝ) < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (coefficient d r / ε) 0)
  have h : 0 < n := by exact_mod_cast (max_lt_iff.mp hn).2
  refine ⟨n,h,?_⟩
  intro m hm q
  have k := h.trans_le hm
  have j := (max_lt_iff.mp hn).1.trans_le (show (n:ℝ) ≤ m by exact_mod_cast hm)
  exact (diagonal_width q k hd r).trans_lt ((div_lt_iff₀' (by positivity)).mpr
    ((div_lt_iff₀ he).mp j))

end Accuracy

section Params

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M k : ℕ} {x d a r : ℚ}

variable {d₀ d₁ e₀ e₁ : ℝ} {dB eB : Box}

theorem root_regularization (h : 0 ≤ d₀) (k : d₀ ≤ d₁) (z : ℝ) :
    Trigger.root d₀ z ≤ Trigger.root d₁ z ∧
    Trigger.root d₁ z - Trigger.root d₀ z ≤ d₁-d₀ := by
  have m := sub_nonneg.mpr k
  have a := Trigger.active_nonneg z
  have g := mul_le_mul_of_nonneg_left (Trigger.root_lower h z) m
  refine ⟨Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ h k 2) _),?_⟩
  rw [sub_le_iff_le_add,Trigger.root,Real.sqrt_le_iff]
  have e : 0 ≤ Trigger.root d₀ z := Real.sqrt_nonneg _
  refine ⟨add_nonneg m e,?_⟩
  have q : (Trigger.root d₀ z)^2 = d₀^2 + Trigger.active z :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) a)
  linarith only [g,q]

theorem source_regularization (h : 0 ≤ d₀) (k : d₀ ≤ d₁)
    (ha : α ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (z : ℝ) :
    source d₀ α t z ≤ source d₁ α t z ∧
    source d₁ α t z - source d₀ α t z ≤ d₁-d₀ := by
  obtain ⟨m,n⟩ := root_regularization h k z
  have g := Trigger.cut_bin z
  have v := speed_range ht
  have f := mul_nonneg zero_le_two v.1
  rw [source,source,flow,flow,add_zero,add_zero,Trigger.shape,Trigger.shape,
    ← mul_sub,← mul_sub,← sub_mul]
  have j := mul_nonneg (sub_nonneg.mpr m) g.1
  exact ⟨mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right m g.1) f) ha.1,
    (mul_le_of_le_one_left (mul_nonneg f j) ha.2).trans
      ((mul_le_of_le_one_left j (by linarith only [v.2])).trans
        ((mul_le_of_le_one_right (sub_nonneg.mpr m) g.2).trans n))⟩

theorem profile_parameters (q : Bool)
    (h₀ : d₀ ∈ Ioc (0:ℝ) (1/4)) (h₁ : d₁ ∈ Ioc (0:ℝ) (1/4))
    (hd : d₀ ≤ d₁) (ha : α ∈ Icc (0:ℝ) 1) (he : e₀ ≤ e₁) :
    profile q d₀ α e₀ 1 ≤ profile q d₁ α e₁ 1 := by
  have f := profile_law q h₀ ha e₀
  have g := profile_law q h₁ ha e₁
  exact comparison q h₀ ha e₀ f.rate g.rate (fun _ _ => le_rfl)
    (fun _ ht => clip_mono q
      (add_le_add (source_regularization h₀.1.le hd ha ht _).1 he))
    (f.zero.trans g.zero.symm).le end_time

theorem parameter_cost (q : Bool)
    (h₀ : d₀ ∈ Ioc (0:ℝ) (1/4)) (h₁ : d₁ ∈ Ioc (0:ℝ) (1/4))
    (hd : d₀ ≤ d₁) (ha : α ∈ Icc (0:ℝ) 1) (he : e₀ ≤ e₁) :
    profile q d₁ α e₁ 1 - profile q d₀ α e₀ 1 ≤
      growth d₀*((d₁-d₀)+(e₁-e₀)) := by
  let f := profile q d₁ α e₁
  let g := profile q d₀ α e₀
  have a := profile_law q h₁ ha e₁
  have b := profile_law q h₀ ha e₀
  have u := add_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr he)
  have o (s) (hs : s ∈ Icc (0:ℝ) 1) (h : 0 < f s - g s) :
      dynamics q d₁ α e₁ s (f s) - dynamics q d₀ α e₀ s (g s) ≤
        Trigger.gain d₀*(f s-g s)+((d₁-d₀)+(e₁-e₀)) := by
    have k := source_regularization h₀.1.le hd ha hs (f s)
    have n := (le_abs_self _).trans (drift h₀.1 ha hs (f s) (g s))
    rw [abs_of_pos h] at n
    have v := Trigger.gain_nonneg d₀
    have z : 0 ≤ Trigger.gain d₀*(f s-g s)+((d₁-d₀)+(e₁-e₀)) :=
      add_nonneg (mul_nonneg v h.le) u
    have j : source d₁ α s (f s) + e₁ - (source d₀ α s (g s) + e₀) ≤
        Trigger.gain d₀*(f s-g s)+((d₁-d₀)+(e₁-e₀)) := by
      linarith only [k.2,n]
    cases q
    · exact j
    exact (max_sub_max_le_max _ _ _ _).trans (max_le j ((sub_self _).trans_le z))
  have r := compare (f:=fun s => f s-g s) (Trigger.gain_nonneg d₀) u
    (fun s hs => (a.rate s hs).sub (b.rate s hs)) (by simp [f,g,a.zero,b.zero]) o end_time
  simpa only [mul_one] using r

end Params

section Mixed

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M k : ℕ} {x d a r : ℚ}

variable {d₀ d₁ e₀ e₁ : ℝ} {dB eB : Box}

def regular (b : Box) :=
  0 < (b.lo:ℝ) ∧ (b.hi:ℝ) ≤ 1/4

theorem box_params (g : regular dB) (h : encloses dB δ) :
    (dB.lo:ℝ) ∈ Ioc (0:ℝ) (1/4) ∧ δ ∈ Ioc (0:ℝ) (1/4) ∧
    (dB.hi:ℝ) ∈ Ioc (0:ℝ) (1/4) :=
  ⟨⟨g.1,h.1.trans (h.2.trans g.2)⟩,⟨g.1.trans_le h.1,h.2.trans g.2⟩,
    ⟨g.1.trans_le (h.1.trans h.2),g.2⟩⟩

/-- Parameter boxes need only contain the real data. The lower and
upper problems use opposite signs for the perturbation. -/
def mixedNode (q : Bool) (D N : ℕ) (d e : Box) (a : ℚ) : Box :=
  let y₀ := evolve false D N d.lo a e.lo N
  let y₁ := evolve false D N d.hi a e.hi N
  let z₀ := evolve q D N d.lo a (-e.hi) N
  let z₁ := evolve q D N d.hi a (-e.lo) N
  let x₀ := exactQ d.lo a
  let x₁ := exactQ d.hi a
  ⟨max (trim q y₀.lo-x₁) (x₀-z₁.hi),max (trim q y₁.hi-x₀) (x₁-z₀.lo)⟩

def mixed (q : Bool) (D N M : ℕ) (d e : Box) : Box :=
  let g := sweep (fun i => mixedNode q D N d e (node M i)) M
  ⟨g.lo,g.hi+margin M⟩

theorem nominal (q : Bool) (D N M : ℕ) (d r : ℚ) :
    mixed q D N M ⟨d,d⟩ ⟨r,r⟩ = certify q D N M d r := rfl

theorem target_order (ha : 0 ≤ α) (hd : d₀ ≤ d₁) :
    target d₀ α 1 ≤ target d₁ α 1 := by
  rw [target_eq ha,target_eq ha]
  linarith only [mul_le_mul_of_nonneg_right hd ha]

theorem mixed_node_encloses (q : Bool) (hD : 0 < D) (hN : 0 < N)
    (g : regular dB) (hd : encloses dB δ) (he : encloses eB ε)
    (ha : (a:ℝ) ∈ Icc (0:ℝ) 1) :
    encloses (mixedNode q D N dB eB a) (deviation q δ ε a) := by
  obtain ⟨j,k,m⟩ := box_params g hd
  have y₀ := (terminal_encloses false hD hN j ha eB.lo).1.trans
    (profile_parameters false j k hd.1 ha he.1)
  have y₁ := (profile_parameters false k m hd.2 ha he.2).trans
    (terminal_encloses false hD hN m ha eB.hi).2
  have z₀ := (terminal_encloses q hD hN j ha (-eB.hi)).1
  have z₁ := (terminal_encloses q hD hN m ha (-eB.lo)).2
  rw [Rat.cast_neg] at z₀ z₁
  have a₀ := z₀.trans (profile_parameters q j k hd.1 ha (neg_le_neg he.2))
  have a₁ := (profile_parameters q k m hd.2 ha (neg_le_neg he.1)).trans z₁
  have b₀ := target_order ha.1 hd.1
  have b₁ := target_order ha.1 hd.2
  simp only [mixedNode,encloses,deviation,Rat.cast_max,Rat.cast_sub,trim_eq,exactQ_eq ha.1]
  exact ⟨max_le_max (sub_le_sub (trim_mono q y₀) b₁) (sub_le_sub b₀ a₁),
    max_le_max (sub_le_sub (trim_mono q y₁) b₀) (sub_le_sub b₁ a₀)⟩

theorem mixed_encloses (q : Bool) (hD : 0 < D) (hN : 0 < N) (hM : 0 < M)
    (g : regular dB) (hd : encloses dB δ) (he : encloses eB ε) :
    encloses (mixed q D N M dB eB) (radius q δ ε) := by
  have j := (box_params g hd).2.1
  let f := fun i => mixedNode q D N dB eB (node M i)
  have m (i) (hi : i ≤ M) : encloses (f i) (deviation q δ ε (node M i)) :=
    mixed_node_encloses q hD hN g hd he (node_box hM hi)
  constructor
  · exact sweep_lo f M (fun i hi => (m i hi).1.trans
      ((radius_max q j ε).2 (mem_image_of_mem _ (node_box hM hi))))
  change radius q δ ε ≤ ((sweep f M).hi + margin M:ℚ)
  rw [Rat.cast_add,margin,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat,
    Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  apply (radius_iff q j _ _).mpr
  intro z hz
  obtain ⟨i,hi,k,hk,h,e⟩ := covers hM hz
  exact (between_nodes q j (node_box hM hi) (node_box hM hk) h ε).trans
    (add_le_add (max_le ((m _ hi).2.trans (sweep_hi f hi)) ((m _ hk).2.trans (sweep_hi f hk)))
      (mul_le_mul_of_nonneg_left e (by norm_num)))

end Mixed

section MixedWidth

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M k : ℕ} {x d a r : ℚ}

variable {d₀ d₁ e₀ e₁ : ℝ} {dB eB : Box}

def parameterWidth (d e : Box) :=
  growth d.lo*((width d:ℝ)+width e)+(width d:ℝ)/4

def timeWidth (d e : Box) (D N : ℕ) :=
  globalError d.lo e.lo D N + globalError d.hi e.hi D N +
  globalError d.lo (-e.hi) D N + globalError d.hi (-e.lo) D N

theorem global_nonneg (hd : 0 < δ) (σ : ℝ) (D N : ℕ) :
    0 ≤ globalError δ σ D N :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))
    (allowance_nonneg hd _ _ _)

theorem endpoint_gap (q : Bool) (hD : 0 < D) (hN : 0 < N)
    (g : regular dB) (hd : encloses dB δ) (ha : (a:ℝ) ∈ Icc (0:ℝ) 1)
    {x y : ℚ} (h : (x:ℝ) ≤ y) :
    ((evolve q D N dB.hi a y N).hi:ℝ) - (evolve q D N dB.lo a x N).lo ≤
      globalError dB.lo x D N + globalError dB.hi y D N +
        growth dB.lo*((width dB:ℝ)+((y:ℝ)-x)) := by
  obtain ⟨j,_,m⟩ := box_params g hd
  have z := terminal_width q hD hN j ha x
  have w := terminal_width q hD hN m ha y
  rw [width,Rat.cast_sub] at z w ⊢
  linarith only [z,w,(terminal_encloses q hD hN j ha x).2,
    (terminal_encloses q hD hN m ha y).1,
    parameter_cost q j m (hd.1.trans hd.2) ha h]

theorem mixed_node_width (q : Bool) (hD : 0 < D) (hN : 0 < N)
    (g : regular dB) (hd : encloses dB δ) (he : encloses eB ε)
    (ha : (a:ℝ) ∈ Icc (0:ℝ) 1) :
    (width (mixedNode q D N dB eB a):ℝ) ≤ parameterWidth dB eB + timeWidth dB eB D N := by
  have j := g.1
  have k := j.trans_le (hd.1.trans hd.2)
  have e := he.1.trans he.2
  have m := endpoint_gap false hD hN g hd ha e
  have n := endpoint_gap q hD hN g hd ha
    (show ((-eB.hi:ℚ):ℝ) ≤ ((-eB.lo:ℚ):ℝ) by
      rw [Rat.cast_neg,Rat.cast_neg]; exact neg_le_neg e)
  rw [Rat.cast_neg,Rat.cast_neg,neg_sub_neg] at n
  have dpos : 0 ≤ (width dB:ℝ) := by rw [width,Rat.cast_sub]; exact sub_nonneg.mpr (hd.1.trans hd.2)
  have l := global_nonneg j eB.lo D N
  have u := global_nonneg k eB.hi D N
  have v := global_nonneg j (-eB.hi) D N
  have w := global_nonneg k (-eB.lo) D N
  have x := add_nonneg (add_nonneg l u)
    (mul_nonneg (growth_pos dB.lo).le (add_nonneg dpos (sub_nonneg.mpr e)))
  have t := trim_diff q m x
  have b : target dB.hi a 1 - target dB.lo a 1 ≤ (width dB:ℝ)/4 := by
    rw [target_eq ha.1,target_eq ha.1,width,Rat.cast_sub]
    linarith only [mul_le_of_le_one_right (sub_nonneg.mpr (hd.1.trans hd.2)) ha.2]
  rw [width,mixedNode,Rat.cast_sub,Rat.cast_max,Rat.cast_max,
    Rat.cast_sub,Rat.cast_sub,Rat.cast_sub,Rat.cast_sub,exactQ_eq ha.1,exactQ_eq ha.1,
    parameterWidth,timeWidth]
  rw [show (width eB:ℝ) = (eB.hi:ℝ)-eB.lo by rw [width,Rat.cast_sub]]
  apply max_diff
  · linarith only [t,b,v,w]
  linarith only [n,b,l,u]

theorem mixed_width (q : Bool) (hD : 0 < D) (hN : 0 < N) (hM : 0 < M)
    (g : regular dB) (hd : encloses dB δ) (he : encloses eB ε) :
    (width (mixed q D N M dB eB):ℝ) ≤
      parameterWidth dB eB + timeWidth dB eB D N + (3/32)*(1/(M:ℝ)) := by
  let f := fun i => mixedNode q D N dB eB (node M i)
  have m := sweep_width f M (fun _ hi => mixed_node_width q hD hN g hd he (node_box hM hi))
  change (( (sweep f M).hi+margin M - (sweep f M).lo:ℚ):ℝ) ≤ _
  rw [width,Rat.cast_sub] at m
  rw [margin,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,
    Rat.cast_ofNat,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  linarith only [m]

end MixedWidth

section Narrow

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M k : ℕ} {x d a r : ℚ}

variable {d₀ d₁ e₀ e₁ : ℝ} {dB eB : Box}

theorem rational_box (x : ℝ) (hh : 0 < h) :
    ∃ b : Box, encloses b x ∧ (width b:ℝ) < h := by
  obtain ⟨a,ha,ax⟩ := exists_rat_btwn (show x-h/2 < x by linarith only [hh])
  obtain ⟨b,bx,hb⟩ := exists_rat_btwn (show x < x+h/2 by linarith only [hh])
  refine ⟨⟨a,b⟩,⟨ax.le,bx.le⟩,?_⟩
  simp only [width,Rat.cast_sub]
  linarith only [ha,hb]

theorem rational_regular (hd : δ ∈ Ioc (0:ℝ) (1/4)) (hh : 0 < h) :
    ∃ b : Box, regular b ∧ encloses b δ ∧ δ/2 ≤ (b.lo:ℝ) ∧ (width b:ℝ) < h := by
  have e := hd.1
  obtain ⟨a,ha,g⟩ := rational_box δ (lt_min hh (show 0 < δ/2 by positivity))
  rw [width,Rat.cast_sub] at g
  have t := lt_min_iff.mp g
  have m : δ/2 ≤ (a.lo:ℝ) := by linarith only [ha.2,t.2]
  refine ⟨⟨a.lo,min a.hi (1/4)⟩,⟨lt_of_lt_of_le (by positivity) m,?_⟩,⟨ha.1,?_⟩,m,?_⟩
  · simp only [Rat.cast_min,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    exact min_le_right _ _
  · simp only [Rat.cast_min,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    exact le_min ha.2 hd.2
  simp only [width,Rat.cast_sub,Rat.cast_min]
  exact (sub_le_sub_right (min_le_left _ _) _).trans_lt t.1

theorem growth_control (hd : d₀ ∈ Ioc (0:ℝ) (1/4)) (hp : 0 < δ)
    (h : δ/2 ≤ d₀) : growth d₀ ≤ Real.exp (1/δ+4) := by
  rw [growth,Real.exp_le_exp,Trigger.gain]
  have q : Real.sqrt (d₀^2+1/2) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith only [pow_le_pow_left₀ hd.1.le hd.2 2]⟩
  exact max_le
    ((div_le_div_of_nonneg_left zero_le_one hp
      (by linarith only [h] : δ ≤ 2*d₀)).trans (le_add_of_nonneg_right (by norm_num)))
    ((by linarith only [q] : 4 * Real.sqrt (d₀^2+1/2) ≤ 4).trans
      (le_add_of_nonneg_left (by positivity)))

theorem narrow_parameters (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ε : ℝ) (hh : 0 < h) :
    ∃ b c : Box, regular b ∧ encloses b δ ∧ encloses c ε ∧ parameterWidth b c < h := by
  let G := Real.exp (1/δ+4)
  have kg : 0 < G := Real.exp_pos _
  let r := h/(4*G+4)
  have m : 0 < r := div_pos hh (by positivity)
  obtain ⟨b,g,hb,l,u⟩ := rational_regular hd m
  obtain ⟨c,hc,w⟩ := rational_box ε m
  have k := growth_control (box_params g hb).1 hd.1 l
  have a := mul_le_mul_of_nonneg_left (add_le_add u.le w.le) (growth_pos (b.lo:ℝ)).le
  have b₀ := mul_le_mul_of_nonneg_right k (add_nonneg m.le m.le)
  have b₁ := mul_pos kg m
  have j : r * (4*G+4) = h := div_mul_cancel₀ _ (by positivity)
  change growth b.lo * (r+r) ≤ G*(r+r) at b₀
  refine ⟨b,c,g,hb,hc,?_⟩
  unfold parameterWidth
  linarith only [u,a,b₀,b₁,m,j]

def factor (b c : Box) :=
  coefficient b.lo c.lo + coefficient b.hi c.hi +
  coefficient b.lo (-c.hi) + coefficient b.hi (-c.lo)

theorem diagonal_cost (hN : 0 < N) (δ σ : ℝ) :
    globalError δ σ (N^2) N + (3/32)*(1/(N:ℝ)) = coefficient δ σ / N := by
  rw [globalError,allowance,coefficient,Nat.cast_pow]
  have hn : 0 < (N:ℝ) := by positivity
  field_simp
  ring

theorem mixed_diagonal (q : Bool) (hN : 0 < N)
    (g : regular dB) (hd : encloses dB δ) (he : encloses eB ε) :
    (width (mixed q (N^2) N N dB eB):ℝ) ≤ parameterWidth dB eB + factor dB eB / N := by
  refine (mixed_width q (pow_pos hN 2) hN hN g hd he).trans ?_
  rw [factor,timeWidth,add_div,add_div,add_div,
    ← diagonal_cost hN,← diagonal_cost hN,← diagonal_cost hN,← diagonal_cost hN]
  linarith only [show 0 ≤ 1/(N:ℝ) by positivity]

/-- Arbitrary real parameters can be enclosed at any prescribed
positive width. Once rational parameter boxes have been chosen, all
sufficiently fine diagonal grids work simultaneously for both radii. -/
theorem real_precision (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ε : ℝ) (hh : 0 < h) :
    ∃ b c : Box, regular b ∧ encloses b δ ∧ encloses c ε ∧
      ∃ n : ℕ, 0 < n ∧ ∀ N ≥ n, ∀ q : Bool,
        encloses (mixed q (N^2) N N b c) (radius q δ ε) ∧
        (width (mixed q (N^2) N N b c):ℝ) < h := by
  obtain ⟨b,c,g,u,v,e⟩ := narrow_parameters hd ε hh
  obtain ⟨n,hn⟩ := exists_nat_gt (max (factor b c / (h-parameterWidth b c)) 0)
  have f : 0 < n := by exact_mod_cast (max_lt_iff.mp hn).2
  refine ⟨b,c,g,u,v,n,f,?_⟩
  intro m hm q
  have k := f.trans_le hm
  have j := (max_lt_iff.mp hn).1.trans_le (show (n:ℝ) ≤ m by exact_mod_cast hm)
  refine ⟨mixed_encloses q (pow_pos k 2) k k g u v,(mixed_diagonal q k g u v).trans_lt ?_⟩
  rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀' (by positivity)]
  exact (div_lt_iff₀ (sub_pos.mpr e)).mp j

end Narrow

section Adaptive

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M k : ℕ} {x d a r : ℚ}

variable {τ : ℚ}

/-- Extra precision keeps roundoff below the first-order time error
without changing the convergence argument. -/
def denominator (N : ℕ) := 65536 * N^2

def diagonal (q : Bool) (d r : ℚ) (N : ℕ) := certify q (denominator N) N N d r

theorem denominator_pos (hN : 0 < N) : 0 < denominator N := by
  unfold denominator
  positivity

theorem adaptive_width (q : Bool) (hN : 0 < N)
    (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (r : ℚ) :
    (width (diagonal q d r N):ℝ) ≤ coefficient d r / N := by
  apply le_trans (certified_width q (denominator_pos hN) hN hN hd r)
  rw [← diagonal_cost hN]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg N))
  apply add_le_add_left
  have k : N^2 ≤ denominator N := Nat.le_mul_of_pos_left _ (by decide)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast k)

theorem eventual_width (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (r : ℚ) (ht : 0 < τ) :
    ∃ n : ℕ, ∀ N ≥ n, ∀ q : Bool, width (diagonal q d r N) < τ := by
  have h : 0 < (τ:ℝ) := Rat.cast_pos.mpr ht
  obtain ⟨n,hn⟩ := exists_nat_gt (max (coefficient d r / (τ:ℝ)) 0)
  have a : 0 < n := by exact_mod_cast (max_lt_iff.mp hn).2
  refine ⟨n,?_⟩
  intro m hm q
  have k := a.trans_le hm
  have j := (max_lt_iff.mp hn).1.trans_le (show (n:ℝ) ≤ m by exact_mod_cast hm)
  exact Rat.cast_lt (K:=ℝ) |>.mp ((adaptive_width q k hd r).trans_lt
    ((div_lt_iff₀' (by positivity)).mpr ((div_lt_iff₀ h).mp j)))

/-- A proof-only bound for termination. The evaluator inspects only
the rational width and doubles the grid if that width is too large. -/
def limitIndex (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (r : ℚ) (ht : 0 < τ) :=
  Classical.choose (eventual_width hd r ht)

theorem before_limit (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (ht : 0 < τ)
    (h : ¬ width (diagonal q d r N) < τ) : N < limitIndex hd r ht := by
  by_contra! k
  exact h (Classical.choose_spec (eventual_width hd r ht) N k q)

structure Result where
  cells : ℕ
  bounds : Box
  deriving Repr

def meets (q : Bool) (d r τ : ℚ) (o : Result) :=
  0 < o.cells ∧ o.bounds = diagonal q d r o.cells ∧
  encloses o.bounds (radius q d r) ∧ width o.bounds < τ

def refineGrid (q : Bool) (d r τ : ℚ) (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4))
    (ht : 0 < τ) (N : ℕ) (hN : 0 < N) : {o : Result // meets q d r τ o} :=
  let b := diagonal q d r N
  if h : width b < τ then
    ⟨⟨N,b⟩,hN,rfl,certified q (denominator_pos hN) hN hN hd r,h⟩
  else refineGrid q d r τ hd ht (N+N) (Nat.add_pos_left hN _)
termination_by limitIndex hd r ht - N
decreasing_by exact Nat.sub_lt_sub_left (before_limit hd ht h) (Nat.lt_add_of_pos_right hN)

end Adaptive

section Solve

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M k : ℕ} {x d a r : ℚ}

variable {τ : ℚ}

def Valid (d r τ : ℚ) := 0 < d ∧ d ≤ 1/4 ∧ 0 ≤ r ∧ 0 < τ

instance validDecidable (d r τ : ℚ) : Decidable (Valid d r τ) := by
  unfold Valid
  infer_instance

theorem valid_regular (h : Valid d r τ) : (d:ℝ) ∈ Ioc (0:ℝ) (1/4) := by
  have k := Rat.cast_le (K:=ℝ) |>.mpr h.2.1
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at k
  exact ⟨Rat.cast_pos.mpr h.1,k⟩

/-- Executable on rationals, including all stopping tests. Starting
from eight time and label cells, double both until the returned
interval is strictly narrower than τ. -/
def solve (q : Bool) (d r τ : ℚ) : Option Result :=
  if h : Valid d r τ then
    some (refineGrid q d r τ (valid_regular h) h.2.2.2 8 (by decide)).val
  else none

theorem solve_valid (q : Bool) (h : Valid d r τ) :
    ∃ o, solve q d r τ = some o ∧ meets q d r τ o := by
  rw [solve,dif_pos h]
  exact ⟨_,rfl,(refineGrid q d r τ (valid_regular h) h.2.2.2 8 (by decide)).property⟩

theorem solve_correct {o : Result} (hm : solve q d r τ = some o) :
    Valid d r τ ∧ meets q d r τ o := by
  by_cases h : Valid d r τ
  · obtain ⟨z,hz,e⟩ := solve_valid q h
    rw [hm] at hz
    exact ⟨h,(Option.some.inj hz).symm ▸ e⟩
  rw [solve,dif_neg h] at hm
  contradiction

theorem solve_none (q : Bool) (d r τ : ℚ) :
    solve q d r τ = none ↔ ¬Valid d r τ := by
  constructor
  · intro h g
    obtain ⟨z,hz,_⟩ := solve_valid q g
    rw [h] at hz
    contradiction
  intro h
  rw [solve,dif_neg h]

theorem solve_midpoint {o : Result} (hm : solve q d r τ = some o) :
    |(middle o.bounds:ℝ) - radius q d r| < (τ:ℝ)/2 := by
  have k := (solve_correct hm).2.2.2
  exact (midpoint k.1).trans_lt (div_lt_div_of_pos_right (Rat.cast_lt.mpr k.2) zero_lt_two)

end Solve

section RowsGrid

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M k : ℕ} {x d a r : ℚ}

variable {τ : ℚ}

open MeasureTheory

variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I} {b U Q R : ℝ} {B : Box}

def leastCost (q : Bool) (p : Flow C E I) (l h : I) (b U Q δ ε : ℝ) :=
  if q then forwardPrice p l h b U Q δ ε else price p l h b U Q δ ε

/-- Testing the lower end of a certificate: a field passing every
original-row tolerance violates any proposed smaller radius. -/
def violation (q : Bool) (p : Flow C E I) (l h : I) (b U Q δ ε R : ℝ) : Prop :=
  ∃ w : Scalar, ContDiff ℝ 1 w ∧
    (∀ x ∈ Trigger.tube b U Q, x 0 = 0 → w x = 0) ∧
    (q = true → Forward b U Q w) ∧ admissible p l h b U Q δ ε w ∧
    ¬(∀ᵐ x ∂volume.restrict (Trigger.tube b U Q), |w x-Trigger.path b U Q δ x| ≤ R)

omit [Fintype C] in
theorem find_violation (g : ¬uniform q p l h b U Q δ ε R) :
    violation q p l h b U Q δ ε R := by
  by_contra u
  apply g
  cases q
  · change Control p l h b U Q δ ε R
    intro w hw hi k
    by_contra n
    exact u ⟨w,hw,hi,by simp,k,n⟩
  change Constrained p l h b U Q δ ε R
  intro w hw k
  by_contra n
  exact u ⟨w,hw.smooth,fun _ _ => hw.zero _,fun _ => hw,k,n⟩

def ValidRows (q : Bool) (p : Flow C E I) (l h : I) (b U Q δ ε : ℝ) (B : Box) :=
  encloses B (leastCost q p l h b U Q δ ε) ∧
    uniform q p l h b U Q δ ε B.hi ∧
      ∀ R < (B.lo:ℝ), violation q p l h b U Q δ ε R

theorem rows_of_enclosure (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) (k : encloses B (radius q δ ε)) :
    ValidRows q p l h b U Q δ ε B := by
  have eq : leastCost q p l h b U Q δ ε = radius q δ ε := by
    cases q
    · exact (prices d hp hz hd he).1
    exact (prices d hp hz hd he).2
  refine ⟨by rw [eq]; exact k,upper_rows q d hp hz hd k.2,?_⟩
  intro R hR
  exact find_violation (fun hv =>
    (not_le.mpr hR) (k.1.trans (lower_rows q d hp hz hd he hv)))

theorem exact_data_rows (q : Bool) (d₀ : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hD : 0 < D) (hN : 0 < N) (hM : 0 < M)
    (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ r) :
    ValidRows q p l h b U Q d r (certify q D N M d r) :=
  rows_of_enclosure d₀ hp hz hd (Rat.cast_nonneg.mpr he) (certified q hD hN hM hd r)

theorem interval_data_rows (q : Bool) (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hD : 0 < D) (hN : 0 < N) (hM : 0 < M) {db eb : Box}
    (g : regular db) (hd : encloses db δ) (he : encloses eb ε) (e : 0 ≤ ε) :
    ValidRows q p l h b U Q δ ε (mixed q D N M db eb) :=
  rows_of_enclosure d hp hz (box_params g hd).2.1 e (mixed_encloses q hD hN hM g hd he)

theorem solve_rows (d₀ : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) {o : Result}
    (hm : solve q d r τ = some o) :
    ValidRows q p l h b U Q d r o.bounds ∧
    |(middle o.bounds:ℝ)-leastCost q p l h b U Q d r| < (τ:ℝ)/2 := by
  obtain ⟨k,_,_,v,w⟩ := solve_correct hm
  have a := rows_of_enclosure d₀ hp hz (valid_regular k) (Rat.cast_nonneg.mpr k.2.2.1) v
  exact ⟨a,(midpoint a.1).trans_lt (div_lt_div_of_pos_right (Rat.cast_lt.mpr w) zero_lt_two)⟩

end RowsGrid

section ExactCases

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

theorem arc_path (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (σ : ℝ) :
    TransportScale.Path δ α |σ| (fun t => α*amplitude t) (fun t => α*speed t)
      (profile false δ α σ) (fun _ => σ) := by
  have m := profile_law false hd ha σ
  refine ⟨hd,ha,⟨by simp [amplitude_zero],?_,?_,?_⟩,?_,m.zero,fun _ _ => le_rfl,fun _ => rfl⟩
  · intro t ht
    exact ⟨mul_nonneg ha.1 (amplitude_nonneg _),
      (mul_le_of_le_one_left (amplitude_nonneg _) ha.2).trans (center_clock.box t ht).2⟩
  · intro t ht
    exact mul_nonneg ha.1 (speed_range ht).1
  · exact fun t _ => (amplitude_rate t).const_mul α
  intro t ht
  refine (m.rate t ht).congr_deriv ?_
  simp only [dynamics,clip,Bool.false_eq_true,if_false,source,flow,add_zero]
  ring

theorem signed_deficit (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ ε) : target δ α 1 - bottom false δ ε α ≤ 1/64+ε := by
  have k := line_deficit (arc_path hd ha (-ε)) end_time
  rwa [abs_neg,abs_of_nonneg he] at k

theorem positive_excess (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (ha : α ∈ Icc (0:ℝ) 1) (he : 0 ≤ ε) (hc : Active δ ε) :
    top q δ ε α-target δ α 1 ≤ ε+phase δ ε/4 := by
  have m := arc_path hd ha ε
  rw [abs_of_nonneg he] at m
  have y : top q δ ε α ≤ profile false δ α ε 1 := by
    cases q
    · exact le_rfl
    exact min_le_right _ _
  exact (sub_le_sub_right y _).trans ((line_high m hc end_time).trans (rise_bound hd he))

theorem signed_end (hd : δ ∈ Ioc (0:ℝ) (1/4)) (σ : ℝ) :
    profile false δ 1 σ 1 = endValue δ σ := by
  have k := profile_law false hd end_time σ
  have y : Law δ σ (profile false δ 1 σ) := by
    refine ⟨k.smooth,k.zero,?_⟩
    intro s hs
    refine (k.rate s hs).congr_deriv ?_
    simp [dynamics,source,clip,flow]
  exact law_unique hd.1 y (central hd σ) end_time

theorem at_one (δ : ℝ) : target δ 1 1 = terminal δ := by
  rw [target,one_mul]
  exact exact_one δ

theorem signed_floor (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : δ/4 ≤ ε) :
    1/64+ε ≤ radius false δ ε := by
  have m : target δ 1 1 - bottom false δ ε 1 ≤ radius false δ ε :=
    (le_max_right _ _).trans ((radius_max false hd ε).2
      (mem_image_of_mem (deviation false δ ε) end_time))
  rw [at_one,bottom,signed_end hd,floor_exact hd he,terminal] at m
  linarith only [m]

theorem signed_small (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : ε ∈ Icc (δ/4) (δ/8+1/256)) :
    radius false δ ε = 1/64+ε := by
  have a : 0 ≤ ε := le_trans (div_nonneg hd.1.le (by norm_num)) he.1
  have k := (phase_test hd.1 (ε:=ε) (show (0:ℝ) ≤ 1/16 by norm_num)).mpr
    (by linarith only [he.2])
  have c := active_seven hd (show ε ≤ 7/64 by linarith only [hd.2,he.2])
  refine le_antisymm ((radius_iff false hd ε _).mpr ?_) (signed_floor hd he.1)
  intro α ha
  exact max_le ((positive_excess false hd ha a c).trans (by linarith only [k]))
    (signed_deficit hd ha a)

theorem forward_deficit (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ ε) : target δ α 1 - bottom true δ ε α ≤ terminal δ := by
  have u := (lower_box hd ha (neg_nonpos.mpr he) end_time).1
  exact (sub_le_self _ u).trans (((lift_strict hd.1).monotone
    (mul_le_of_le_one_left (amplitude_nonneg 1) ha.2)).trans_eq (exact_one δ))

theorem forward_zero (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (he : 3*Real.sqrt 3/16*δ ≤ ε) : bottom true δ ε 1 = 0 := by
  have m := profile_law true hd end_time (-ε)
  have k := (pos_stopped hd).mpr he
  have a := pos_law hd (-ε)
  have e (s y : ℝ) : dynamics true δ 1 (-ε) s y = directed δ (-ε) s y := by
    simp [dynamics,clip,source,directed,flow]
  have n : bottom true δ ε 1 ≤ posEnd δ (-ε) :=
    comparison (x:=profile true δ 1 (-ε)) (y:=posCenter δ (-ε)) true hd end_time (-ε) m.rate a.rate (fun _ _ => le_rfl)
      (fun _ _ => (e _ _).le) (m.zero.trans a.zero.symm).le end_time
  have z : 0 ≤ ε := le_trans (mul_nonneg (by positivity) hd.1.le) he
  exact (n.trans_eq k).antisymm (lower_box hd end_time (neg_nonpos.mpr z) end_time).1

theorem forward_small (hd : δ ∈ Ioc (0:ℝ) (1/4))
    (he : ε ∈ Icc (3*Real.sqrt 3/16*δ) (δ/10+1/400)) : radius true δ ε = terminal δ := by
  have a : 0 ≤ ε := le_trans (mul_nonneg (by positivity) hd.1.le) he.1
  have k := (phase_test hd.1 (ε:=ε) (show (0:ℝ) ≤ 1/20 by norm_num)).mpr
    (by linarith only [he.2])
  have c := active_seven hd (show ε ≤ 7/64 by linarith only [hd.2,he.2])
  have m : target δ 1 1 - bottom true δ ε 1 ≤ radius true δ ε :=
    (le_max_right _ _).trans ((radius_max true hd ε).2
      (mem_image_of_mem (deviation true δ ε) end_time))
  rw [at_one,forward_zero hd he.1,sub_zero] at m
  refine le_antisymm ((radius_iff true hd ε _).mpr ?_) m
  intro α ha
  exact max_le ((positive_excess true hd ha a c).trans
    (by unfold terminal; linarith only [k,he.2,hd.1]))
    (forward_deficit hd ha a)

end ExactCases

section Saturated

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

theorem zero_label (hd : δ ∈ Ioc (0:ℝ) (1/4)) (σ : ℝ) : profile false δ 0 σ 1 = σ := by
  have a := profile_law false hd (left_mem_Icc.mpr zero_le_one) σ
  have d (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt (profile false δ 0 σ) σ s :=
    (a.rate s hs).congr_deriv (by simp [dynamics,clip,source])
  have g := derivative_lower zero_le_one d (fun _ _ => le_refl σ)
  have k := derivative_upper zero_le_one d (fun _ _ => le_refl σ)
  rw [a.zero,sub_zero,one_mul,zero_add] at g k
  exact k.antisymm g

theorem forward_ceiling (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) :
    radius true δ ε ≤ 1/4 := by
  apply (radius_iff true hd ε _).mpr
  intro α ha
  exact max_le
    ((sub_le_self _ (target_box hd ha end_time).1).trans (min_le_left _ _))
    ((forward_deficit hd ha he).trans (by unfold terminal; linarith only [hd.2]))

/-- At high tolerance the sharp uniform radius is fixed by labels
approaching the material wall, irrespective of positive δ. -/
theorem forward_cap_iff (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε) :
    radius true δ ε = 1/4 ↔ 1/4 ≤ ε := by
  constructor
  · intro k
    obtain ⟨a,ha,m⟩ := (radius_max true hd ε).1
    rw [k,deviation,max_eq_iff] at m
    rcases m with g|g
    · rcases ha.1.eq_or_lt with h|h
      · have p : top true δ ε 0 ≤ ε := (min_le_right _ _).trans_eq (zero_label hd _)
        subst a
        linarith only [g.1,p,(target_box hd ha end_time).1]
      have z : 0 < target δ a 1 := by
        rw [target_eq ha.1]
        have b := hd.1
        positivity
      have p : top true δ ε a ≤ 1/4 := min_le_left _ _
      linarith only [z,p,g.1]
    have r := forward_deficit hd ha he
    unfold terminal at r
    linarith only [r,g.1,hd.2]
  intro g
  apply (forward_ceiling hd he).antisymm
  have h : deviation true δ ε 0 ≤ radius true δ ε :=
    (radius_max true hd ε).2 (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one))
  have k := (max_le_iff.mp h).1
  simpa only [top,if_true,zero_label hd,min_eq_left g,target,zero_mul,lift_zero,sub_zero] using k

theorem source_limited (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (z : ℝ) :
    source δ α t z ≤ (9/8)*α*speed t := by
  rw [source,flow,add_zero]
  linarith only [mul_le_mul_of_nonneg_left
    (shape_bound hd z) (mul_nonneg ha.1 (speed_range ht).1)]

theorem signed_large_bound (hd : δ ∈ Ioc (0:ℝ) (1/4)) (ha : α ∈ Icc (0:ℝ) 1)
    (he : 1/2 ≤ ε) :
    profile false δ α ε 1 ≤ ε+(9/8)*α*amplitude (1/(2*ε)) := by
  let y := profile false δ α ε
  let τ := 1/(2*ε)
  have p : 0 < ε := by linarith only [he]
  have h : τ ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold τ; positivity,(div_le_one (by positivity)).mpr (by linarith only [he])⟩
  have g := profile_law false hd ha ε
  have dy (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt y (source δ α s (y s)+ε) s :=
    g.rate _ hs
  have early : y τ ≤ (9/8)*α*amplitude τ+τ*ε := by
    have i : Icc 0 τ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right h.2
    have m := derivative_upper (f:=fun s => y s - (9/8)*α*amplitude s) (u:=ε) h.1
      (fun s hs => (dy s (i hs)).sub ((amplitude_rate s).const_mul (9/8*α)))
      (fun s hs => by linarith only [source_limited hd ha (i hs) (y s)])
    change y τ - _ ≤ y 0 - _ + _ at m
    rw [show y 0 = 0 from g.zero,amplitude_zero] at m
    linarith only [m]
  have i : Icc τ 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left h.1
  have late (s) (hs : s ∈ Icc τ 1) : source δ α s (y s)+ε ≤ ε := by
    have b : Icc 0 s ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hs.2
    have f := derivative_lower (f:=y) (l:=ε) (i hs).1 (fun t ht => dy _ (b ht))
      (fun t ht => le_add_of_nonneg_left (source_nonneg hd ha (b ht) _))
    have m : 1/2 ≤ y s := by
      rw [show y 0 = 0 from g.zero] at f
      linarith only [f,(div_le_iff₀ (by positivity : 0 < 2*ε)).mp hs.1]
    rw [source,flow,Trigger.shape,Trigger.cut_stopped m]
    simp
  have k := derivative_upper (f:=y) h.2 (fun s hs => dy s (i hs)) late
  change y 1 ≤ ε+9/8*α*amplitude τ
  linarith only [k,early]

theorem signed_large (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 1/2 ≤ ε)
    (h : 9 ≤ (1+8*δ)*(1+4*ε^2)) : radius false δ ε = 1/64+ε := by
  have m : δ/4 ≤ ε := by linarith only [hd.2,he]
  have p : 0 < ε := by linarith only [he]
  have k : (9/8)*amplitude (1/(2*ε)) ≤ 1/32+δ/4 := by
    rw [show amplitude (1/(2*ε)) = 1/(4*(1+4*ε^2)) by
      rw [amplitude]; field_simp; ring]
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h]
  refine le_antisymm ((radius_iff false hd ε _).mpr ?_) (signed_floor hd m)
  intro α ha
  refine max_le ?_ (signed_deficit hd ha p.le)
  change profile false δ α ε 1 - target δ α 1 ≤ _
  rw [target_eq ha.1]
  linarith only [signed_large_bound hd ha he,mul_le_mul_of_nonneg_left k ha.1,
    sq_nonneg (1-α)]

end Saturated

section Unattained

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {b U Q : ℝ} {x : X} {w : Scalar}

theorem tube_compact (b U Q : ℝ) : IsCompact (Trigger.tube b U Q) := by
  let z : X := ![1,1+(|U|+|b|)+|Q|,1,1]
  refine (isCompact_Icc (a := -z) (b := z)).of_isClosed_subset
    (Trigger.tube_closed b U Q) ?_
  intro x hx
  have m : |x 0| ≤ 1 := by rw [abs_of_nonneg hx.1.1]; exact hx.1.2
  have a : |x 2| ≤ 1 := hx.2 1
  have c : |x 3| ≤ 1 := hx.2 2
  have y : |U+b*x 2| ≤ |U|+|b| := by
    apply le_trans (abs_add_le _ _)
    rw [abs_mul]
    exact add_le_add_left (mul_le_of_le_one_right (abs_nonneg _) a) _
  have u : |(U+b*x 2)*x 0| ≤ |U|+|b| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) m).trans y
  have e : |x 1| ≤ 1+(|U|+|b|)+|Q| := by
    have g : |x 1-(U+b*x 2)*x 0+Q| ≤ 1 := hx.2 0
    rw [abs_le] at u g ⊢
    constructor <;> linarith only [u.1,u.2,g.1,g.2,le_abs_self Q,neg_le_abs Q]
  have f (i : Slot) : |x i| ≤ z i := by
    fin_cases i
    · exact m
    · exact e
    · exact a
    exact c
  exact ⟨fun i => (abs_le.mp (f i)).1,fun i => (abs_le.mp (f i)).2⟩

theorem wall_of_zero (e : Trigger.beta b U Q x = 0) : Trigger.wall b U Q x := by
  rw [Trigger.beta,mul_eq_zero] at e
  obtain ⟨i,_,k⟩ := Finset.prod_eq_zero_iff.mp (e.resolve_left (by norm_num))
  rw [Trigger.gate] at k
  have h := (div_eq_zero_iff.mp (pow_eq_zero k)).resolve_right (by positivity)
  refine ⟨i,?_⟩
  have m : |Trigger.label b U Q x i| = |(1:ℝ)| := by
    rw [abs_eq_iff_mul_self_eq]
    linarith only [h]
  rwa [abs_one] at m

theorem point_strict (hd : δ ∈ Ioc (0:ℝ) (1/4)) (hw : Forward b U Q w)
    (hx : x ∈ Trigger.tube b U Q) : |w x-Trigger.path b U Q δ x| < 1/4 := by
  have a := hw.range x hx
  have g := Trigger.path_nonneg b U Q hd.1.le x
  have z := Trigger.path_le b U Q hd.2 x
  have f (k : w x = 0) : w x-Trigger.path b U Q δ x < 1/4 := by
    linarith only [k,g]
  apply abs_sub_lt_iff.mpr
  refine ⟨?_,by linarith only [z,a.1]⟩
  rcases hx.1.1.eq_or_lt with k|k
  · exact f (hw.zero x k.symm)
  rcases (Trigger.beta_bounds b U Q x).1.eq_or_lt with e|e
  · exact f (hw.wall x (wall_of_zero e.symm))
  have n : 0 < Trigger.path b U Q δ x := by
    have d := hd.1
    unfold Trigger.path Trigger.amp
    positivity
  linarith only [n,a.2]

/-- In the saturated regime the supremum over fields is not attained.
Each individual continuous forward field admits a strictly smaller
uniform bound, even at the wall. -/
theorem strict_field (hd : δ ∈ Ioc (0:ℝ) (1/4)) (hw : Forward b U Q w) :
    ∃ R < 1/4, ∀ x ∈ Trigger.tube b U Q, |w x-Trigger.path b U Q δ x| ≤ R := by
  have h : Continuous (fun x => |w x-Trigger.path b U Q δ x|) :=
    (hw.smooth.continuous.sub (Trigger.path_c1 b U Q δ).continuous).abs
  obtain ⟨y,hy,m⟩ := (tube_compact b U Q).exists_isMaxOn
    ⟨_,Trigger.terminal_mem _ _ _⟩ h.continuousOn
  exact ⟨_,point_strict hd hw hy,fun _ k => m k⟩

end Unattained

section Direct

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M k : ℕ} {x d a r : ℚ}

variable {τ : ℚ}

/-- Exact rational branches. Comparisons to the stopped threshold
use its square and the positivity hypotheses checked by compute. -/
def closedValue (q : Bool) (d r : ℚ) : Option ℚ :=
  if r = 0 then some 0
  else if q then
    if 1/4 ≤ r then some (1/4)
    else if 27*d^2 ≤ 256*r^2 ∧ r ≤ d/10 + 1/400 then some (1/64+d/4)
    else none
  else if d/4 ≤ r ∧ r ≤ d/8 + 1/256 then some (1/64+r)
  else if 1/2 ≤ r ∧ 9 ≤ (1+8*d)*(1+4*r^2) then some (1/64+r)
  else none

theorem threshold_sq (he : 0 ≤ ε) (h : 27*δ^2 ≤ 256*ε^2) :
    3*Real.sqrt 3/16*δ ≤ ε := by
  apply le_of_sq_le_sq _ he
  rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  linarith only [h]

theorem closed_signed (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (hr : r ≠ 0)
    (e : closedValue false d r = some x) : radius false d r = x := by
  simp only [closedValue,if_neg hr,Bool.false_eq_true,if_false] at e
  split_ifs at e with h k
  · obtain ⟨a,b⟩ := h
    have m := Rat.cast_le (K:=ℝ) |>.mpr a
    have n := Rat.cast_le (K:=ℝ) |>.mpr b
    rw [← Option.some.inj e]
    push_cast at m n ⊢
    exact signed_small hd ⟨m,n⟩
  · obtain ⟨a,b⟩ := k
    have m := Rat.cast_le (K:=ℝ) |>.mpr a
    have n := Rat.cast_le (K:=ℝ) |>.mpr b
    rw [← Option.some.inj e]
    push_cast at m n ⊢
    exact signed_large hd m n

theorem closed_forward (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (hr : 0 < r)
    (e : closedValue true d r = some x) : radius true d r = x := by
  simp only [closedValue,if_neg hr.ne',if_true] at e
  have p : 0 ≤ (r:ℝ) := Rat.cast_nonneg.mpr hr.le
  split_ifs at e with h k
  · have m := Rat.cast_le (K:=ℝ) |>.mpr h
    rw [← Option.some.inj e]
    push_cast at m ⊢
    exact (forward_cap_iff hd p).mpr m
  · obtain ⟨a,b⟩ := k
    have m := Rat.cast_le (K:=ℝ) |>.mpr a
    have n := Rat.cast_le (K:=ℝ) |>.mpr b
    rw [← Option.some.inj e]
    push_cast at m n ⊢
    exact forward_small hd ⟨threshold_sq p m,n⟩

theorem closed_correct (hd : (d:ℝ) ∈ Ioc (0:ℝ) (1/4)) (hr : 0 ≤ r)
    (e : closedValue q d r = some x) : radius q d r = x := by
  rcases hr.eq_or_lt with g|g
  · subst r
    simp [closedValue] at e
    rw [← e,Rat.cast_zero,radius_zero q hd]
  cases q
  · exact closed_signed hd g.ne' e
  exact closed_forward hd g e

end Direct

section Computed

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M k : ℕ} {x d a r : ℚ}

variable {τ : ℚ}

open MeasureTheory

variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I} {b U Q R : ℝ} {B : Box}

/-- Public evaluator. A result with cells = 0 was obtained from an
exact formula. A positive count denotes the grid used in each of the
two directions, time and material label. -/
def compute (q : Bool) (d r τ : ℚ) : Option Result :=
  if Valid d r τ then
    match closedValue q d r with
    | some x => some ⟨0,⟨x,x⟩⟩
    | none => solve q d r τ
  else none

theorem compute_valid (q : Bool) (k : Valid d r τ) :
    ∃ o, compute q d r τ = some o := by
  rw [compute,if_pos k]
  cases closedValue q d r with
  | some x => exact ⟨_,rfl⟩
  | none =>
    obtain ⟨y,hy,_⟩ := solve_valid q k
    exact ⟨y,hy⟩

theorem compute_correct {o : Result} (hm : compute q d r τ = some o) :
    Valid d r τ ∧ encloses o.bounds (radius q d r) ∧ width o.bounds < τ ∧
      (o.cells = 0 → o.bounds.lo = o.bounds.hi) ∧
      (0 < o.cells → o.bounds = diagonal q d r o.cells) := by
  by_cases h : Valid d r τ
  · rw [compute,if_pos h] at hm
    cases e : closedValue q d r with
    | some x =>
      rw [e] at hm
      have k := closed_correct (valid_regular h) h.2.2.1 e
      rw [← Option.some.inj hm]
      exact ⟨h,⟨k.ge,k.le⟩,by simpa [width] using h.2.2.2,fun _ => rfl,
        fun g => False.elim ((lt_irrefl (0:ℕ)) g)⟩
    | none =>
      rw [e] at hm
      obtain ⟨_,hn,hb,v,w⟩ := solve_correct hm
      exact ⟨h,v,w,fun g => False.elim (hn.ne' g),fun _ => hb⟩
  rw [compute,if_neg h] at hm
  contradiction

theorem compute_rows (d₀ : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone) {o : Result}
    (hm : compute q d r τ = some o) :
    ValidRows q p l h b U Q d r o.bounds ∧
    |(middle o.bounds:ℝ)-leastCost q p l h b U Q d r| < (τ:ℝ)/2 := by
  obtain ⟨k,v,w,_⟩ := compute_correct hm
  have a := rows_of_enclosure d₀ hp hz (valid_regular k) (Rat.cast_nonneg.mpr k.2.2.1) v
  exact ⟨a,(midpoint a.1).trans_lt (div_lt_div_of_pos_right (Rat.cast_lt.mpr w) zero_lt_two)⟩

theorem capped_nonattainment (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 1/4 ≤ ε) :
    forwardPrice p l h b U Q δ ε = 1/4 ∧
    (∀ w, Forward b U Q w → ∃ R < 1/4, ∀ x ∈ Trigger.tube b U Q,
      |w x-Trigger.path b U Q δ x| ≤ R) ∧
    ∀ R < 1/4, violation true p l h b U Q δ ε R := by
  have e := le_trans (by norm_num : (0:ℝ) ≤ 1/4) he
  have k := (forward_cap_iff hd e).mpr he
  exact ⟨(prices d hp hz hd e).2.trans k,fun _ => strict_field hd,
    fun _ hr => find_violation (fun g =>
      (not_le.mpr hr) (k.ge.trans (lower_rows true d hp hz hd e g)))⟩

end Computed

section RecoveryPhase

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

def progress (δ ε t : ℝ) := phase δ (profile true δ 1 (-ε) t)

theorem progress_pos (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε)
    (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ progress δ ε t :=
  (phase_zero δ).symm.trans_le ((phase_strict hd.1).monotone
    (lower_box hd end_time (neg_nonpos.mpr he) ht).1)

theorem progress_bound (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 0 ≤ ε)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hm : s ≤ t)
    (hl : 0 ≤ l) (hc : l ≤ progress δ ε s) :
    progress δ ε s + (amplitude t - amplitude s) -
      (t-s) * (ε/(2*(δ+l))) ≤ progress δ ε t := by
  let y := profile true δ 1 (-ε)
  have p := profile_law true hd end_time (-ε)
  have i : Icc s t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hs.1 ht.2
  have k (x) (hx : x ∈ Icc s t) := (phase_deriv hd.1 (p.rate _ (i hx))).sub (amplitude_rate x)
  have m (x) (hx : x ∈ Icc s t) :
      -(ε/(2*(δ+l))) ≤ dynamics true δ 1 (-ε) x (y x) /
        TransportBound.slope δ (phase δ (y x)) - speed x := by
    have h := lower_box hd end_time (neg_nonpos.mpr he) (i hx)
    have w := shape_slope hd.1 (y x)
    rw [Trigger.cut_active h.2,mul_one] at w
    have n := slope_pos hd.1 (phase δ (y x))
    have a : l ≤ phase δ (y x) := hc.trans ((phase_strict hd.1).monotone
      (directed_mono hd end_time (-ε) hs (i hx) hx.1))
    have b : 2*(δ+l) ≤ TransportBound.slope δ (phase δ (y x)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (a.trans (le_max_left _ _)) _) zero_le_two
    have e := hd.1
    apply le_trans (neg_le_neg (div_le_div_of_nonneg_left he (by positivity) b))
    change -(ε/_) ≤ max (source δ 1 x (y x) + -ε) 0 / _ - _
    refine le_trans ?_ (sub_le_sub_right
      (div_le_div_of_nonneg_right (le_max_left _ _) n.le) _)
    rw [source,flow,add_zero,one_mul,le_sub_iff_add_le,← neg_div,
      ← mul_div_cancel_right₀ (speed x) n.ne',← add_div,div_le_div_iff_of_pos_right n]
    field_simp
    linarith only [congrArg (fun z => speed x*z) w]
  have j := derivative_lower (f:=fun z => progress δ ε z - amplitude z) hm k m
  dsimp only at j
  linarith only [j]

theorem progress_recovered (hd : δ ∈ Ioc (0:ℝ) (1/100000)) :
    13/125 ≤ progress δ (δ/5) 1 := by
  have d := hd.1
  have g : δ ∈ Ioc (0:ℝ) (1/4) := ⟨d,hd.2.trans (by norm_num)⟩
  have s : (1/4:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have t : (3/10:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have p : 0 ≤ δ/5 := by positivity
  have h := progress_pos g p s
  have a := progress_bound g p s t (by norm_num) le_rfl h
  rw [show δ/5/(2*(δ+0)) = 1/10 by field_simp; ring] at a
  norm_num [amplitude] at a
  have l : 9/10000 ≤ progress δ (δ/5) (3/10) := by linarith only [a,h]
  have b := progress_bound g p t end_time t.2 (by norm_num) l
  have m : δ/5/(2*(δ+9/10000)) ≤ 1/900 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hd.2,d])
  norm_num [amplitude] at b
  linarith only [b,m,l]

end RecoveryPhase

section InteriorPeak

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

theorem partial_stop (hd : δ ∈ Ioc (0:ℝ) (1/4)) (he : 63*δ/320 ≤ ε) :
    bottom true δ ε (3/5) = 0 := by
  have a : (3/5:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have y := profile_law true hd a (-ε)
  have k : bottom true δ ε (3/5) ≤ 0 := by
    refine comparison (x:=profile true δ (3/5) (-ε)) true hd a (-ε) y.rate
      (y:=fun _ => 0) (g:=fun _ => 0) (fun _ _ => hasDerivAt_const _ _)
      (fun _ _ => le_rfl) ?_ y.zero.le end_time
    intro s _
    apply max_le _ le_rfl
    have m := Trigger.speed_sharp 0 0 0 (arc 0 0 (Trigger.terminal 0 0) s)
    rw [centre_speed] at m
    have n : Real.sqrt 3 ≤ 7/4 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have p : speed s ≤ 21/128 := by linarith only [n,(le_abs_self _).trans m]
    rw [source,flow,Trigger.shape,Trigger.cut_active (by norm_num),Trigger.root,
      Trigger.active,max_self,min_eq_right zero_le_one,add_zero,add_zero,
      Real.sqrt_sq hd.1.le]
    linarith only [he,mul_le_mul_of_nonneg_right p hd.1.le]
  exact k.antisymm (lower_box hd a
    (neg_nonpos.mpr (show 0 ≤ ε by linarith only [he,hd.1])) end_time).1

theorem interior_floor (hd : δ ∈ Ioc (0:ℝ) (1/4)) :
    9/1600+3*δ/20 ≤ radius true δ (δ/5) := by
  have a : (3/5:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have k := (max_le_iff.mp ((radius_max true hd (δ/5)).2
    (mem_image_of_mem _ a))).2
  rw [target_eq a.1,partial_stop hd (by linarith only [hd.1])] at k
  linarith only [k]

theorem small_excess (q : Bool) (hd : δ ∈ Ioc (0:ℝ) (1/100000)) (ha : α ∈ Icc (0:ℝ) 1) :
    top q δ (δ/5) α - target δ α 1 < 1/200 := by
  have d := hd.1
  have g : δ ∈ Ioc (0:ℝ) (1/4) := ⟨d,hd.2.trans (by norm_num)⟩
  have k := positive_excess q g ha (show 0 ≤ δ/5 by positivity)
    (active_seven g (by linarith only [hd.2]))
  have p := (TransportLimit.phase_le d (δ/5)).trans (Real.sqrt_le_iff.mpr
    (show 0 ≤ (1/500:ℝ) ∧ δ/5 ≤ (1/500:ℝ)^2 from ⟨by norm_num,by linarith only [hd.2]⟩))
  linarith only [k,p,hd.2]

theorem center_gap (hd : δ ∈ Ioc (0:ℝ) (1/100000)) :
    deviation true δ (δ/5) 1 < 1/200 := by
  have k := (lift_strict hd.1).monotone (progress_recovered hd)
  rw [progress,lift_phase hd.1,lift_nonneg _ (by norm_num)] at k
  refine max_lt (small_excess true hd end_time) ?_
  rw [at_one,terminal,bottom]
  linarith only [k,hd.2,hd.1]

/-- The material centre is not always the critical line. For a whole
interval of regularizations, each maximizing forward label is interior
and its adverse deviation is the deficit. -/
theorem interior_maximizer (hd : δ ∈ Ioc (0:ℝ) (1/100000))
    (ha : α ∈ Icc (0:ℝ) 1)
    (hm : deviation true δ (δ/5) α = radius true δ (δ/5)) :
    α ∈ Ioo (0:ℝ) 1 ∧
    target δ α 1 - bottom true δ (δ/5) α = radius true δ (δ/5) := by
  have g : δ ∈ Ioc (0:ℝ) (1/4) := ⟨hd.1,hd.2.trans (by norm_num)⟩
  have r : 1/200 < radius true δ (δ/5) := by linarith only [interior_floor g,hd.1]
  have n := small_excess true hd ha
  have k : target δ α 1 - bottom true δ (δ/5) α = radius true δ (δ/5) :=
    ((max_eq_iff.mp hm).resolve_left (fun e => (n.trans r).ne e.1)).1
  refine ⟨⟨?_,?_⟩,k⟩
  · apply lt_of_le_of_ne ha.1
    intro h
    subst α
    have m := (lower_box g ha
      (neg_nonpos.mpr (div_nonneg hd.1.le (show (0:ℝ) ≤ 5 by norm_num))) end_time).1
    rw [bottom,target,zero_mul,lift_zero] at k
    linarith only [r,k,m]
  apply lt_of_le_of_ne ha.2
  rintro rfl
  exact (center_gap hd).trans r |>.ne <| hm

end InteriorPeak

section Missed

open TransportBound TransportScale TransportTransition TransportPlateau TransportEnvelope

variable {δ α β σ t s h ε l u : ℝ} {q : Bool}

variable {D N M k : ℕ} {x d a r : ℚ}

variable {τ : ℚ}

open MeasureTheory

variable {C E I : Type*} [MeasurableSpace E] [Fintype C] [Fintype I] [DecidableEq I]
  {p : Flow C E I} {l h : I} {b U Q R : ℝ} {B : Box}

theorem centre_control (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/100000)) {w : Scalar} (hw : Forward b U Q w)
    (hr : admissible p l h b U Q δ (δ/5) w)
    (x : X) (hx : x ∈ Trigger.tube b U Q) (ha : level b U Q x = 1) :
    |w x-Trigger.path b U Q δ x| < 1/200 := by
  have g : δ ∈ Ioc (0:ℝ) (1/4) := ⟨hd.1,hd.2.trans (by norm_num)⟩
  have m := (tube_rows d hp hw.smooth _ (input_cont _ _ _ _ hw.smooth.continuous) hz).mp hr
  have k := line_path b U Q g hw.smooth (hw.zero _ (arc_time _ _ x 0))
    (fun _ hs => m _ (TransportLimit.inside hx hs))
  have a (s) (hs : s ∈ Icc (0:ℝ) 1) :=
    (hw.inc _ (TransportLimit.inside hx hs)).trans_eq
      ((normalized_rate k hs).unique (arc_value b U hw.smooth x s)).symm
  have z := profile_lower k true (fun _ => a) hx.1
  have u := profile_upper k hx.1
  simp only [Function.comp_apply,arc_here,ha] at z u
  rw [← target_level,ha]
  have e := k.error_nonneg
  apply abs_sub_lt_iff.mpr
  exact ⟨(sub_le_sub_right u _).trans_lt
      ((high_mono g end_time e hx.1 end_time hx.1.2).trans_lt (small_excess false hd end_time)),
    (sub_le_sub_left z _).trans_lt
      ((low_mono true g end_time e hx.1 end_time hx.1.2).trans_lt
        (max_lt_iff.mp (center_gap hd)).2)⟩

/-- A single admissible C¹ field passes all centre-line checks at
1/200 but exceeds that radius at a terminal point with label 3/5. -/
theorem missed_by_centre (d : Carrier.Pair p l h b U) (hp : Solution p)
    (hz : Trigger.tube b U Q ⊆ p.geo.zone)
    (hd : δ ∈ Ioc (0:ℝ) (1/100000)) :
    ∃ w : Scalar, Forward b U Q w ∧ admissible p l h b U Q δ (δ/5) w ∧
      (∀ x ∈ Trigger.tube b U Q, level b U Q x = 1 → |w x-Trigger.path b U Q δ x| < 1/200) ∧
      ∃ x ∈ Trigger.tube b U Q, x 0 = 1 ∧ level b U Q x = 3/5 ∧
        9/1600+3*δ/20 = |w x-Trigger.path b U Q δ x| ∧
        1/200 < |w x-Trigger.path b U Q δ x| := by
  have g : δ ∈ Ioc (0:ℝ) (1/4) := ⟨hd.1,hd.2.trans (by norm_num)⟩
  have h : (3/5:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have a : 0 ≤ 63*δ/320 := by linarith only [hd.1]
  have e : 63*δ/320 < δ/5 := by linarith only [hd.1]
  obtain ⟨w,_,_,f,v,k⟩ := realize d hp hz (bottom_family true g a) e h
  obtain ⟨x,hx,ht,ha⟩ := terminal_label b U Q h
  have f₁ := f rfl
  refine ⟨w,f₁,v,centre_control d hp hz hd f₁ v,x,hx,ht,ha,?_⟩
  have z : w x = 0 := by
    rw [k _ ha,ht]
    exact partial_stop g le_rfl
  rw [z,zero_sub,abs_neg,abs_of_nonneg (Trigger.path_nonneg b U Q hd.1.le _),
    ← target_level,ha,ht,target_eq h.1]
  constructor <;> linarith only [hd.1]

end Missed

end Kasumi.TransportGrid

end

#print axioms Kasumi.TransportGrid.midpoint
#print axioms Kasumi.TransportGrid.down_le
#print axioms Kasumi.TransportGrid.le_up
#print axioms Kasumi.TransportGrid.sqDown_nonneg
#print axioms Kasumi.TransportGrid.sqDown_sq
#print axioms Kasumi.TransportGrid.sqUp_sq
#print axioms Kasumi.TransportGrid.sqrt_interval
#print axioms Kasumi.TransportGrid.active_eq
#print axioms Kasumi.TransportGrid.cut_eq
#print axioms Kasumi.TransportGrid.positive_eq
#print axioms Kasumi.TransportGrid.active_sign
#print axioms Kasumi.TransportGrid.root_bracket
#print axioms Kasumi.TransportGrid.shape_bracket
#print axioms Kasumi.TransportGrid.speed_eq
#print axioms Kasumi.TransportGrid.speed_nonneg
#print axioms Kasumi.TransportGrid.speed_bracket
#print axioms Kasumi.TransportGrid.dynamics_eq
#print axioms Kasumi.TransportGrid.slopes_bound
#print axioms Kasumi.TransportGrid.derivative_lower
#print axioms Kasumi.TransportGrid.derivative_upper
#print axioms Kasumi.TransportGrid.crude
#print axioms Kasumi.TransportGrid.segment
#print axioms Kasumi.TransportGrid.step_encloses
#print axioms Kasumi.TransportGrid.node_cast
#print axioms Kasumi.TransportGrid.node_box
#print axioms Kasumi.TransportGrid.node_order
#print axioms Kasumi.TransportGrid.evolve_encloses
#print axioms Kasumi.TransportGrid.terminal_encloses
#print axioms Kasumi.TransportGrid.target_eq
#print axioms Kasumi.TransportGrid.exactQ_eq
#print axioms Kasumi.TransportGrid.trim_eq
#print axioms Kasumi.TransportGrid.trim_mono
#print axioms Kasumi.TransportGrid.node_encloses
#print axioms Kasumi.TransportGrid.ordered
#print axioms Kasumi.TransportGrid.target_variation
#print axioms Kasumi.TransportGrid.between_nodes
#print axioms Kasumi.TransportGrid.sweep_lo
#print axioms Kasumi.TransportGrid.sweep_hi
#print axioms Kasumi.TransportGrid.covers
#print axioms Kasumi.TransportGrid.scan_lo
#print axioms Kasumi.TransportGrid.scan_hi
#print axioms Kasumi.TransportGrid.certified
#print axioms Kasumi.TransportGrid.sensitivity_pos
#print axioms Kasumi.TransportGrid.local_pos
#print axioms Kasumi.TransportGrid.denominator_gap
#print axioms Kasumi.TransportGrid.speed_unit
#print axioms Kasumi.TransportGrid.speed_width
#print axioms Kasumi.TransportGrid.widen_width
#print axioms Kasumi.TransportGrid.root_width
#print axioms Kasumi.TransportGrid.root_bound
#print axioms Kasumi.TransportGrid.root_margin
#print axioms Kasumi.TransportGrid.shape_width
#print axioms Kasumi.TransportGrid.up_slope_width
#print axioms Kasumi.TransportGrid.slope_width
#print axioms Kasumi.TransportGrid.rounding_width
#print axioms Kasumi.TransportGrid.step_margin
#print axioms Kasumi.TransportGrid.step_width
#print axioms Kasumi.TransportGrid.allowance_nonneg
#print axioms Kasumi.TransportGrid.node_step
#print axioms Kasumi.TransportGrid.grow
#print axioms Kasumi.TransportGrid.evolve_width
#print axioms Kasumi.TransportGrid.terminal_width
#print axioms Kasumi.TransportGrid.max_diff
#print axioms Kasumi.TransportGrid.trim_diff
#print axioms Kasumi.TransportGrid.node_width
#print axioms Kasumi.TransportGrid.sweep_width
#print axioms Kasumi.TransportGrid.certified_width
#print axioms Kasumi.TransportGrid.diagonal_width
#print axioms Kasumi.TransportGrid.arbitrarily_narrow
#print axioms Kasumi.TransportGrid.root_regularization
#print axioms Kasumi.TransportGrid.source_regularization
#print axioms Kasumi.TransportGrid.profile_parameters
#print axioms Kasumi.TransportGrid.parameter_cost
#print axioms Kasumi.TransportGrid.box_params
#print axioms Kasumi.TransportGrid.nominal
#print axioms Kasumi.TransportGrid.target_order
#print axioms Kasumi.TransportGrid.mixed_node_encloses
#print axioms Kasumi.TransportGrid.mixed_encloses
#print axioms Kasumi.TransportGrid.global_nonneg
#print axioms Kasumi.TransportGrid.endpoint_gap
#print axioms Kasumi.TransportGrid.mixed_node_width
#print axioms Kasumi.TransportGrid.mixed_width
#print axioms Kasumi.TransportGrid.rational_box
#print axioms Kasumi.TransportGrid.rational_regular
#print axioms Kasumi.TransportGrid.growth_control
#print axioms Kasumi.TransportGrid.narrow_parameters
#print axioms Kasumi.TransportGrid.diagonal_cost
#print axioms Kasumi.TransportGrid.mixed_diagonal
#print axioms Kasumi.TransportGrid.real_precision
#print axioms Kasumi.TransportGrid.denominator_pos
#print axioms Kasumi.TransportGrid.adaptive_width
#print axioms Kasumi.TransportGrid.eventual_width
#print axioms Kasumi.TransportGrid.before_limit
#print axioms Kasumi.TransportGrid.valid_regular
#print axioms Kasumi.TransportGrid.solve_valid
#print axioms Kasumi.TransportGrid.solve_correct
#print axioms Kasumi.TransportGrid.solve_none
#print axioms Kasumi.TransportGrid.solve_midpoint
#print axioms Kasumi.TransportGrid.find_violation
#print axioms Kasumi.TransportGrid.rows_of_enclosure
#print axioms Kasumi.TransportGrid.exact_data_rows
#print axioms Kasumi.TransportGrid.interval_data_rows
#print axioms Kasumi.TransportGrid.solve_rows
#print axioms Kasumi.TransportGrid.arc_path
#print axioms Kasumi.TransportGrid.signed_deficit
#print axioms Kasumi.TransportGrid.positive_excess
#print axioms Kasumi.TransportGrid.signed_end
#print axioms Kasumi.TransportGrid.at_one
#print axioms Kasumi.TransportGrid.signed_floor
#print axioms Kasumi.TransportGrid.signed_small
#print axioms Kasumi.TransportGrid.forward_deficit
#print axioms Kasumi.TransportGrid.forward_zero
#print axioms Kasumi.TransportGrid.forward_small
#print axioms Kasumi.TransportGrid.zero_label
#print axioms Kasumi.TransportGrid.forward_ceiling
#print axioms Kasumi.TransportGrid.forward_cap_iff
#print axioms Kasumi.TransportGrid.source_limited
#print axioms Kasumi.TransportGrid.signed_large_bound
#print axioms Kasumi.TransportGrid.signed_large
#print axioms Kasumi.TransportGrid.tube_compact
#print axioms Kasumi.TransportGrid.wall_of_zero
#print axioms Kasumi.TransportGrid.point_strict
#print axioms Kasumi.TransportGrid.strict_field
#print axioms Kasumi.TransportGrid.threshold_sq
#print axioms Kasumi.TransportGrid.closed_signed
#print axioms Kasumi.TransportGrid.closed_forward
#print axioms Kasumi.TransportGrid.closed_correct
#print axioms Kasumi.TransportGrid.compute_valid
#print axioms Kasumi.TransportGrid.compute_correct
#print axioms Kasumi.TransportGrid.compute_rows
#print axioms Kasumi.TransportGrid.capped_nonattainment
#print axioms Kasumi.TransportGrid.progress_pos
#print axioms Kasumi.TransportGrid.progress_bound
#print axioms Kasumi.TransportGrid.progress_recovered
#print axioms Kasumi.TransportGrid.partial_stop
#print axioms Kasumi.TransportGrid.interior_floor
#print axioms Kasumi.TransportGrid.small_excess
#print axioms Kasumi.TransportGrid.center_gap
#print axioms Kasumi.TransportGrid.interior_maximizer
#print axioms Kasumi.TransportGrid.centre_control
#print axioms Kasumi.TransportGrid.missed_by_centre
