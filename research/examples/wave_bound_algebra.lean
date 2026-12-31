import drive_motion

/-! Rational enclosures for the sup norm and strength sensitivity of the extended state.
Every estimate applies to pairs of strengths, with no margin above one in its constants. -/

namespace Kasumi.Drive.Bound

structure Budget where
  value : ℚ
  slope : ℚ
  deriving Repr

namespace Budget

def fixed (v : ℚ) : Budget := ⟨v,0⟩

def plus (u v : Budget) : Budget := ⟨u.value + v.value, u.slope + v.slope⟩

def times (u v : Budget) : Budget :=
  ⟨u.value * v.value, u.slope * v.value + u.value * v.slope⟩

def join (u v : Budget) : Budget :=
  ⟨max u.value v.value, max u.slope v.slope⟩

def repeatSum (u : Budget) (n : ℕ) : Budget := ⟨n*u.value, n*u.slope⟩

def square (u : Budget) : Budget := times u u

end Budget

end Kasumi.Drive.Bound

namespace Kasumi.Drive.Bound
open Coupled General Set

open Budget

noncomputable def strengths (R : ℚ) : Set ℝ := Ioc 1 (R : ℝ)

structure Good (R : ℚ) {V : Type*} [NormedAddCommGroup V] (f : ℝ → V) (u : Budget) : Prop where
  size : 0 ≤ (u.value : ℝ)
  gain : 0 ≤ (u.slope : ℝ)
  mag : ∀ x ∈ strengths R, ‖f x‖ ≤ (u.value : ℝ)
  rate : ∀ x ∈ strengths R, ∀ y ∈ strengths R, ‖f x - f y‖ ≤ (u.slope : ℝ) * |x - y|

namespace Good

variable {R : ℚ} {u v : Budget} {V T : Type*} [NormedAddCommGroup V] [NormedAddCommGroup T]
  {f g : ℝ → V} {h : ℝ → T}

theorem const {x : V} {m : ℚ} (hx : ‖x‖ ≤ (m : ℝ)) :
    Good R (fun _ => x) (fixed m) := by
  refine ⟨(norm_nonneg _).trans hx, by simp [fixed], fun _ _ => hx, ?_⟩
  simp [fixed]

theorem number {x : ℝ} {m : ℚ} (hx : |x| ≤ (m : ℝ)) :
    Good R (fun _ => x) (fixed m) :=
  const ((Real.norm_eq_abs x).trans_le hx)

theorem weaken (hf : Good R f u)
    (hm : (u.value : ℝ) ≤ (v.value : ℝ)) (hk : (u.slope : ℝ) ≤ (v.slope : ℝ)) :
    Good R f v :=
  ⟨hf.size.trans hm, hf.gain.trans hk, fun x hx => (hf.mag x hx).trans hm,
    fun x hx y hy => (hf.rate x hx y hy).trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _))⟩

theorem congr (hf : Good R f u) (he : ∀ x ∈ strengths R, f x = g x) :
    Good R g u := by
  refine ⟨hf.size,hf.gain,?_,?_⟩
  · intro x hx
    rw [← he x hx]
    exact hf.mag x hx
  · intro x hx y hy
    rw [← he x hx,← he y hy]
    exact hf.rate x hx y hy

theorem joinL (hf : Good R f u) (w : Budget) : Good R f (u.join w) :=
  hf.weaken (by simp [Budget.join]) (by simp [Budget.join])

theorem joinR (hf : Good R f u) (w : Budget) : Good R f (w.join u) :=
  hf.weaken (by simp [Budget.join]) (by simp [Budget.join])

theorem zero (hf : Good R f u) : Good R (fun _ => (0 : T)) u := by
  refine ⟨hf.size,hf.gain,?_,?_⟩
  · intro _ _
    simpa only [norm_zero] using hf.size
  · intro x _ y _
    simpa using mul_nonneg hf.gain (abs_nonneg (x-y))

theorem branch (c : Prop) [Decidable c] (hf : Good R f u) (hg : Good R g u) :
    Good R (fun x => if c then f x else g x) u := by
  by_cases hc : c
  · simpa only [if_pos hc] using hf
  · simpa only [if_neg hc] using hg

theorem whenTrue (hf : Good R f u) (c : Prop) [Decidable c] :
    Good R (fun x => if c then f x else 0) u := branch c hf hf.zero

theorem neg (hf : Good R f u) : Good R (fun x => -f x) u := by
  refine ⟨hf.size,hf.gain,?_,?_⟩
  · exact fun x hx => (norm_neg _).trans_le (hf.mag x hx)
  · intro x hx y hy
    rw [← neg_sub', norm_neg]
    exact hf.rate x hx y hy

theorem add (hf : Good R f u) (hg : Good R g v) :
    Good R (fun x => f x + g x) (u.plus v) := by
  simp only [plus,Rat.cast_add]
  refine ⟨by simpa using add_nonneg hf.size hg.size, by simpa using add_nonneg hf.gain hg.gain,
    ?_,?_⟩
  · intro x hx
    simpa using (norm_add_le _ _).trans (add_le_add (hf.mag x hx) (hg.mag x hx))
  · intro x hx y hy
    rw [add_sub_add_comm]
    simpa [add_mul] using
      (norm_add_le _ _).trans (add_le_add (hf.rate x hx y hy) (hg.rate x hx y hy))

theorem sub (hf : Good R f u) (hg : Good R g v) :
    Good R (fun x => f x - g x) (u.plus v) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem prod (hf : Good R f u) (hh : Good R h v) :
    Good R (fun x => (f x,h x)) (u.join v) := by
  have h₁ := hf.joinL v
  have h₂ := hh.joinR u
  refine ⟨h₁.size,h₁.gain,?_,?_⟩
  · exact fun x hx => norm_prod_le_iff.mpr ⟨h₁.mag x hx,h₂.mag x hx⟩
  · exact fun x hx y hy => norm_prod_le_iff.mpr ⟨h₁.rate x hx y hy,h₂.rate x hx y hy⟩

theorem pi {I : Type*} [Fintype I] [Nonempty I] {F : ℝ → I → V}
    (hF : ∀ i, Good R (fun x => F x i) u) : Good R F u := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hm := (hF i).size
  have hk := (hF i).gain
  exact ⟨hm,hk,fun x hx => (pi_norm_le_iff_of_nonneg hm).mpr (fun j => (hF j).mag x hx),
    fun x hx y hy => (pi_norm_le_iff_of_nonneg (mul_nonneg hk (abs_nonneg _))).mpr
      (fun j => (hF j).rate x hx y hy)⟩

theorem sum {I : Type*} [Fintype I] [Nonempty I] {F : I → ℝ → V}
    (hF : ∀ i, Good R (F i) u) :
    Good R (fun x => ∑ i, F i x) (u.repeatSum (Fintype.card I)) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hm := (hF i).size
  have hk := (hF i).gain
  refine ⟨by simp only [repeatSum,Rat.cast_mul,Rat.cast_natCast]; positivity,
    by simp only [repeatSum,Rat.cast_mul,Rat.cast_natCast]; positivity,?_,?_⟩
  · intro x hx
    refine (norm_sum_le _ _).trans ?_
    exact (Finset.sum_le_sum (fun j _ => (hF j).mag x hx)).trans_eq
      (by simp [repeatSum,nsmul_eq_mul])
  · intro x hx y hy
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    exact (Finset.sum_le_sum (fun j _ => (hF j).rate x hx y hy)).trans_eq
      (by simp [repeatSum,nsmul_eq_mul,mul_assoc])

variable {a b : ℝ → ℝ}

theorem mul (ha : Good R a u) (hb : Good R b v) :
    Good R (fun x => a x * b x) (u.times v) := by
  refine ⟨by simpa [times] using mul_nonneg ha.size hb.size,
    by simpa [times] using add_nonneg (mul_nonneg ha.gain hb.size) (mul_nonneg ha.size hb.gain),
    ?_,?_⟩
  · intro x hx
    rw [norm_mul]
    simpa [times] using mul_le_mul (ha.mag x hx) (hb.mag x hx) (norm_nonneg _) ha.size
  · intro x hx y hy
    rw [show a x*b x - a y*b y = (a x-a y)*b x + a y*(b x-b y) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    have h₁ := mul_le_mul (ha.rate x hx y hy) (hb.mag x hx) (norm_nonneg _)
      (mul_nonneg ha.gain (abs_nonneg _))
    have h₂ := mul_le_mul (ha.mag y hy) (hb.rate x hx y hy) (norm_nonneg _) ha.size
    exact (add_le_add h₁ h₂).trans_eq (by simp [times]; ring)

theorem sq (ha : Good R a u) : Good R (fun x => a x ^ 2) u.square := by
  simpa only [pow_two] using ha.mul ha

end Good

end Kasumi.Drive.Bound

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

def expSeries (u : ℚ) (n : ℕ) : ℚ :=
  (∑ m ∈ Finset.range n, u ^ m / m.factorial) + u ^ n * (n+1 : ℚ) / (n.factorial * (n : ℚ))

def splitExp (A : ℚ) (n : ℕ) : ℚ :=
  (expSeries 1 n)^⌊A⌋₊ * expSeries (A-⌊A⌋₊) n

def roundedExp (A : ℚ) : ℚ :=
  ⌈1000000 * splitExp A 12⌉₊ / (1000000 : ℚ)

theorem expSeries_ge {u : ℚ} {n : ℕ} (hl : 0 ≤ u) (hu : u ≤ 1) (hn : 0 < n) :
    Real.exp u ≤ (expSeries u n : ℝ) := by
  unfold expSeries
  push_cast
  exact Real.exp_bound' (by exact_mod_cast hl) (by exact_mod_cast hu) hn

theorem splitExp_ge {A : ℚ} {n : ℕ} (hA : 0 ≤ A) (hn : 0 < n) :
    Real.exp A ≤ (splitExp A n : ℝ) := by
  have he : Real.exp 1 ≤ (expSeries 1 n : ℝ) := by
    simpa only [Rat.cast_one] using expSeries_ge (u := 1) zero_le_one le_rfl hn
  have hu := expSeries_ge (sub_nonneg.mpr (Nat.floor_le hA))
    (by linarith [Nat.lt_floor_add_one A]) hn
  rw [Rat.cast_sub,Rat.cast_natCast] at hu
  have hh := pow_le_pow_left₀ (Real.exp_pos 1).le he ⌊A⌋₊
  rw [← Real.exp_nat_mul,mul_one] at hh
  have hb := mul_le_mul hh hu (Real.exp_pos _).le ((Real.exp_pos _).le.trans hh)
  rw [← Real.exp_add,add_sub_cancel] at hb
  simpa only [splitExp,Rat.cast_mul,Rat.cast_pow] using hb

theorem roundedExp_ge {A : ℚ} (hA : 0 ≤ A) : Real.exp A ≤ (roundedExp A : ℝ) := by
  refine (splitExp_ge hA (n := 12) (by norm_num)).trans (Rat.cast_le.mpr ?_)
  rw [roundedExp,le_div_iff₀ (by norm_num),mul_comm]
  exact Nat.le_ceil _

end Kasumi.Drive.Bound

/-! Non-polynomial operations. The exponential envelope can be supplied independently
or evaluated using rational arithmetic and a natural-number ceiling. -/

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

theorem exp_diff {x y E : ℝ} (hx : Real.exp x ≤ E) (hy : Real.exp y ≤ E) :
    |Real.exp x - Real.exp y| ≤ E * |x - y| := by
  have aux : ∀ a b : ℝ, Real.exp a ≤ E → Real.exp a - Real.exp b ≤ E * |a-b| := by
    intro a b ha
    have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b-a)) (Real.exp_pos a).le
    rw [Real.exp_sub,div_mul_cancel₀ _ (Real.exp_pos a).ne'] at hm
    have he := mul_le_mul (le_abs_self (a-b)) ha (Real.exp_pos _).le (abs_nonneg _)
    nlinarith only [hm,he]
  exact abs_sub_le_iff.mpr ⟨aux _ _ hx, by rw [abs_sub_comm]; exact aux _ _ hy⟩

theorem log_diff {x y : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) :
    |Real.log x - Real.log y| ≤ 2 * |x-y| := by
  have aux : ∀ a b : ℝ, 1/2 ≤ a → 1/2 ≤ b → Real.log a - Real.log b ≤ 2 * |a-b| := by
    intro a b ha hb
    have ha' : 0 < a := by linarith
    have hb' : 0 < b := by linarith
    rw [← Real.log_div ha'.ne' hb'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha' hb')).trans ?_
    rw [div_sub_one hb'.ne',div_le_iff₀ hb']
    nlinarith only [le_abs_self (a-b),mul_le_mul_of_nonneg_left hb (abs_nonneg (a-b))]
  exact abs_sub_le_iff.mpr ⟨aux _ _ hx hy, by rw [abs_sub_comm]; exact aux _ _ hy hx⟩

theorem atan_diff (x y : ℝ) : ‖Real.arctan x - Real.arctan y‖ ≤ ‖x-y‖ := by
  have bound : ∀ t ∈ (univ : Set ℝ), ‖deriv Real.arctan t‖ ≤ 1 := by
    intro t _
    rw [(Real.hasDerivAt_arctan t).deriv, Real.norm_of_nonneg (by positivity)]
    exact div_le_self zero_le_one (le_add_of_nonneg_right (sq_nonneg _))
  simpa only [one_mul] using (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (Real.hasDerivAt_arctan t).differentiableAt) bound (mem_univ y) (mem_univ x)

namespace Good

variable {R : ℚ} {u : Budget} {f : ℝ → ℝ}

theorem idStrength (hR : 1 ≤ (R : ℝ)) : Good R (fun x => x) ⟨R,1⟩ := by
  refine ⟨zero_le_one.trans hR,by norm_num,?_,?_⟩
  · intro x hx
    exact (Real.norm_of_nonneg (zero_le_one.trans hx.1.le)).trans_le hx.2
  · simp [Real.norm_eq_abs]

theorem reciprocal (hf : Good R f u) (h : ∀ x ∈ strengths R, 1 ≤ f x) :
    Good R (fun x => (f x)⁻¹) ⟨1,u.slope⟩ := by
  refine ⟨by norm_num,hf.gain,?_,?_⟩
  · intro x hx
    have hp := zero_le_one.trans (h x hx)
    simpa [Real.norm_of_nonneg (inv_nonneg.mpr hp)] using inv_le_one_of_one_le₀ (h x hx)
  · intro x hx y hy
    have hm := one_le_mul_of_one_le_of_one_le (h x hx) (h y hy)
    rw [inv_sub_inv (zero_lt_one.trans_le (h x hx)).ne' (zero_lt_one.trans_le (h y hy)).ne',
      Real.norm_eq_abs,abs_div,abs_of_pos (zero_lt_one.trans_le hm),abs_sub_comm]
    exact (div_le_self (abs_nonneg _) hm).trans
      ((Real.norm_eq_abs _).symm.trans_le (hf.rate x hx y hy))

theorem exponential {E : ℚ} (hf : Good R f u) (he : Real.exp u.value ≤ (E : ℝ)) :
    Good R (fun x => Real.exp (f x)) ⟨E,E*u.slope⟩ := by
  have hp := (Real.exp_pos _).le.trans he
  have hb : ∀ x ∈ strengths R, Real.exp (f x) ≤ (E : ℝ) := by
    intro x hx
    exact (Real.exp_monotone ((le_abs_self (f x)).trans
      ((Real.norm_eq_abs _).symm.trans_le (hf.mag x hx)))).trans he
  refine ⟨hp,by simpa using mul_nonneg hp hf.gain,?_,?_⟩
  · exact fun x hx => (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le (hb x hx)
  · intro x hx y hy
    simp only [Real.norm_eq_abs,Rat.cast_mul,mul_assoc]
    refine (exp_diff (hb x hx) (hb y hy)).trans (mul_le_mul_of_nonneg_left ?_ hp)
    simpa only [Real.norm_eq_abs] using hf.rate x hx y hy

theorem logarithm (hf : Good R f u) (h : ∀ x ∈ strengths R, 1/2 ≤ f x) :
    Good R (fun x => Real.log (f x)) ⟨max 1 u.value, 2*u.slope⟩ := by
  refine ⟨by simp,by norm_num; exact Rat.cast_nonneg.mp hf.gain,?_,?_⟩
  · intro x hx
    have hp : 0 < f x := by linarith [h x hx]
    simp only [Real.norm_eq_abs,Rat.cast_max,Rat.cast_one]
    refine abs_le.mpr ⟨?_,?_⟩
    · rw [neg_le,← Real.log_inv]
      refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)).trans (le_max_of_le_left ?_)
      rw [← one_div]
      exact sub_le_iff_le_add.mpr ((div_le_iff₀ hp).mpr (by linarith [h x hx]))
    · have hs := (le_abs_self (f x)).trans ((Real.norm_eq_abs _).symm.trans_le (hf.mag x hx))
      exact (Real.log_le_sub_one_of_pos hp).trans (le_max_of_le_right (by linarith))
  · intro x hx y hy
    norm_num only [Real.norm_eq_abs,Rat.cast_mul,Rat.cast_ofNat,mul_assoc]
    refine (log_diff (h x hx) (h y hy)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    simpa only [Real.norm_eq_abs] using hf.rate x hx y hy

theorem atan (hf : Good R f u) : Good R (fun x => Real.arctan (f x)) ⟨2,u.slope⟩ := by
  refine ⟨by norm_num,hf.gain,?_,?_⟩
  · intro x _
    norm_num only [Real.norm_eq_abs,Rat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith [Real.pi_le_four,Real.neg_pi_div_two_lt_arctan (f x)],
      by linarith [Real.pi_le_four,Real.arctan_lt_pi_div_two (f x)]⟩
  · exact fun x hx y hy => (atan_diff _ _).trans (hf.rate x hx y hy)

end Good

end Kasumi.Drive.Bound

/-! The rational radius R bounds absolute values. A bounds the signed transverse phase
in absolute value. Sub-windows can use a tighter A than the full cube. -/

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

structure Cube (R : ℚ) (M Y Z b a : ℝ) (W : Set X) : Prop where
  wide : 1 ≤ (R : ℝ)
  m : |M| ≤ (R : ℝ)
  y : |Y| ≤ (R : ℝ)
  z : |Z| ≤ (R : ℝ)
  left : |b| ≤ (R : ℝ)
  right : |a| ≤ (R : ℝ)
  forward : ∀ p ∈ W, 0 ≤ p 0
  coord : ∀ p ∈ W, ∀ i, |p i| ≤ (R : ℝ)

structure Point (R A E : ℚ) (M Y Z b a : ℝ) (p : X) : Prop where
  wide : 1 ≤ (R : ℝ)
  m : |M| ≤ (R : ℝ)
  left : |b| ≤ (R : ℝ)
  right : |a| ≤ (R : ℝ)
  forward : 0 ≤ p 0
  coord : ∀ i, |p i| ≤ (R : ℝ)
  phase : |-Z * p 2 + Y * p 3| ≤ (A : ℝ)
  exposure : Real.exp A ≤ (E : ℝ)

def phaseCap (R : ℚ) : ℚ := 2*R^2

variable {R A E : ℚ} {M Y Z b a : ℝ} {p : X} {W : Set X}

namespace Cube

theorem point (h : Cube R M Y Z b a W) (hp : p ∈ W)
    (he : Real.exp (phaseCap R) ≤ (E : ℝ)) :
    Point R (phaseCap R) E M Y Z b a p := by
  refine ⟨h.wide,h.m,h.left,h.right,h.forward p hp,h.coord p hp,?_,he⟩
  have hr := zero_le_one.trans h.wide
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg]
  exact (add_le_add (mul_le_mul h.z (h.coord p hp 2) (abs_nonneg _) hr)
    (mul_le_mul h.y (h.coord p hp 3) (abs_nonneg _) hr)).trans_eq (by simp [phaseCap]; ring)

end Cube

def waveCap (R : ℚ) : Budget := ⟨R,1⟩

def frameCap (R : ℚ) : Budget := (fixed R).plus (waveCap R)

def distanceCap (R : ℚ) : Budget := (fixed R).plus ((frameCap R).times (fixed R))

theorem strength (hR : 1 ≤ (R : ℝ)) :
    Good R (fun x => (wave x).Q) (waveCap R) :=
  (Good.idStrength hR).congr fun _ hx => (wave_Q hx.1).symm

theorem unitCap : Good R (fun _ => (1 : ℝ)) (fixed 1) := Good.number (by norm_num)

theorem zeroCap : Good R (fun _ => (0 : ℝ)) (fixed 0) := Good.number (by norm_num)

namespace Point

theorem frame (h : Point R A E M Y Z b a p) :
    Good R (fun x => M - (wave x).Q) (frameCap R) :=
  (Good.number h.m).sub (strength h.wide)

theorem distance (h : Point R A E M Y Z b a p) :
    Good R (fun x => Slide.distance (M - (wave x).Q) p) (distanceCap R) :=
  (Good.number (h.coord 1)).sub (h.frame.mul (Good.number (h.coord 0)))

end Point

/-- Bounds in the order used by the bulk observable, before input, entropy and transfer. -/
structure Nine where
  density : Budget
  velocity : Budget
  energy : Budget
  pressure : Budget
  flux : Budget
  deformation : Budget
  stored : Budget
  viscosity : Budget
  stress : Budget
  deriving Repr

namespace Nine

def join (s t : Nine) : Nine where
  density := s.density.join t.density
  velocity := s.velocity.join t.velocity
  energy := s.energy.join t.energy
  pressure := s.pressure.join t.pressure
  flux := s.flux.join t.flux
  deformation := s.deformation.join t.deformation
  stored := s.stored.join t.stored
  viscosity := s.viscosity.join t.viscosity
  stress := s.stress.join t.stress

def adjust (s : Nine) (d force heat : Budget) : Nine :=
  { s with
    flux := s.flux.plus (d.times heat)
    viscosity := s.viscosity.plus (d.times force)
    stress := s.stress.plus (d.times force) }

end Nine

structure Material (R : ℚ) (p : X) (f : ℝ → Bulk.Field) (s : Nine) : Prop where
  density : Good R (fun x => (f x).ρ p) s.density
  velocity : ∀ j, Good R (fun x => (f x).v p j) s.velocity
  energy : Good R (fun x => (f x).e p) s.energy
  pressure : Good R (fun x => (f x).pressure p) s.pressure
  flux : ∀ j, Good R (fun x => (f x).q p j) s.flux
  deformation : ∀ i j, Good R (fun x => (f x).F p i j) s.deformation
  stored : Good R (fun x => (f x).W ((f x).F p)) s.stored
  viscosity : ∀ i j, Good R (fun x => (f x).τ p i j) s.viscosity
  stress : ∀ i j, Good R (fun x => (f x).stress p i j) s.stress

namespace Material

variable {s : Nine} {f : ℝ → Bulk.Field}

theorem joinL (h : Material R p f s) (t : Nine) :
    Material R p f (s.join t) where
  density := h.density.joinL _
  velocity j := (h.velocity j).joinL _
  energy := h.energy.joinL _
  pressure := h.pressure.joinL _
  flux j := (h.flux j).joinL _
  deformation i j := (h.deformation i j).joinL _
  stored := h.stored.joinL _
  viscosity i j := (h.viscosity i j).joinL _
  stress i j := (h.stress i j).joinL _

theorem joinR (h : Material R p f s) (t : Nine) :
    Material R p f (t.join s) where
  density := h.density.joinR _
  velocity j := (h.velocity j).joinR _
  energy := h.energy.joinR _
  pressure := h.pressure.joinR _
  flux j := (h.flux j).joinR _
  deformation i j := (h.deformation i j).joinR _
  stored := h.stored.joinR _
  viscosity i j := (h.viscosity i j).joinR _
  stress i j := (h.stress i j).joinR _

theorem adjust (h : Material R p f s) {d force heat : Budget}
    {v : ℝ → ℝ} {F H : ℝ → Scalar}
    (hd : Good R (fun x => Slide.distance (v x) p) d)
    (hF : Good R (fun x => F x p) force)
    (hH : Good R (fun x => H x p) heat) :
    Material R p (fun x => Axial.adjust (v x) (F x) (H x) (f x)) (s.adjust d force heat) := by
  refine ⟨h.density,h.velocity,h.energy,h.pressure,?_,h.deformation,h.stored,?_,?_⟩
  · exact fun j => (h.flux j).add ((hd.mul hH).whenTrue (j = 0))
  · exact fun i j => (h.viscosity i j).sub ((hd.mul hF).whenTrue (i = 0 ∧ j = 0))
  · intro i j
    refine ((h.stress i j).sub ((hd.mul hF).whenTrue (i = 0 ∧ j = 0))).congr ?_
    intro x _
    simp only [Bulk.Field.stress,Axial.adjust]
    ring

end Material

end Kasumi.Drive.Bound

#print axioms Kasumi.Drive.Bound.Good.const
#print axioms Kasumi.Drive.Bound.Good.number
#print axioms Kasumi.Drive.Bound.Good.weaken
#print axioms Kasumi.Drive.Bound.Good.congr
#print axioms Kasumi.Drive.Bound.Good.joinL
#print axioms Kasumi.Drive.Bound.Good.joinR
#print axioms Kasumi.Drive.Bound.Good.zero
#print axioms Kasumi.Drive.Bound.Good.branch
#print axioms Kasumi.Drive.Bound.Good.whenTrue
#print axioms Kasumi.Drive.Bound.Good.neg
#print axioms Kasumi.Drive.Bound.Good.add
#print axioms Kasumi.Drive.Bound.Good.sub
#print axioms Kasumi.Drive.Bound.Good.prod
#print axioms Kasumi.Drive.Bound.Good.pi
#print axioms Kasumi.Drive.Bound.Good.sum
#print axioms Kasumi.Drive.Bound.Good.mul
#print axioms Kasumi.Drive.Bound.Good.sq
#print axioms Kasumi.Drive.Bound.expSeries_ge
#print axioms Kasumi.Drive.Bound.splitExp_ge
#print axioms Kasumi.Drive.Bound.roundedExp_ge
#print axioms Kasumi.Drive.Bound.exp_diff
#print axioms Kasumi.Drive.Bound.log_diff
#print axioms Kasumi.Drive.Bound.atan_diff
#print axioms Kasumi.Drive.Bound.Good.idStrength
#print axioms Kasumi.Drive.Bound.Good.reciprocal
#print axioms Kasumi.Drive.Bound.Good.exponential
#print axioms Kasumi.Drive.Bound.Good.logarithm
#print axioms Kasumi.Drive.Bound.Good.atan
#print axioms Kasumi.Drive.Bound.Cube.point
#print axioms Kasumi.Drive.Bound.strength
#print axioms Kasumi.Drive.Bound.unitCap
#print axioms Kasumi.Drive.Bound.zeroCap
#print axioms Kasumi.Drive.Bound.Point.frame
#print axioms Kasumi.Drive.Bound.Point.distance
#print axioms Kasumi.Drive.Bound.Material.joinL
#print axioms Kasumi.Drive.Bound.Material.joinR
#print axioms Kasumi.Drive.Bound.Material.adjust
