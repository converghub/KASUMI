import drive_joint

/-! Certifying one feasible shock for two simultaneous errors.

The inverse endpoint brackets give an inner interval [P,Q] and an
outer interval. Bisect the crossing on [P,Q], accepting an exact tie
on the left. The smaller retained fraction of the two output widths
turns this computation into a lower bound on all feasible rates and
an upper bound attained or bettered by an explicit rational estimate.

For fixed work, use issueJoint and issue_spec. For a positive tolerance,
solveJoint, solve_iff and solve_joint give the finite algorithm, its
domain and the three width guarantees. The sonic endpoint can be open.
All costs count exact rational bisection steps, not bit operations.
-/
namespace Kasumi.Drive
open Set

/-! ## The two active endpoint constraints -/
section

variable {L H t : ℝ} {S : Set ℝ}

/-- Every interior point lies strictly below the chord of the heat curve. -/
theorem chord_heat (hL : 1 ≤ L) (ho : L < H) (ht : t ∈ Ioo (0 : ℝ) 1) :
    heat (point L H t) - heat L < t*(heat H-heat L) := by
  let m := point L H t
  obtain ⟨hl,hu⟩ : m ∈ Ioo L H := point_interior ho ht
  have hm := hL.trans hl.le
  have hv {a b : ℝ} (h : 1 ≤ a) (hab : a < b) :=
    exists_hasDerivAt_eq_slope heat heatSlope hab
      (fun _ hz => (heat_derivative (h.trans hz.1)).continuousAt.continuousWithinAt)
      (fun _ hz => heat_derivative (h.trans hz.1.le))
  obtain ⟨a,ha,ea⟩ := hv hL hl
  obtain ⟨b,hb,eb⟩ := hv hm hu
  have hs := slope_increasing (hL.trans ha.1.le) (hm.trans hb.1.le) (ha.2.trans hb.1)
  rw [ea,eb,div_lt_div_iff₀ (sub_pos.mpr hl) (sub_pos.mpr hu)] at hs
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr ho.le)
  have aux : m - L = t*(H-L) := by simp [m,point]
  change (heat m-heat L)*(H-L) < _
  rw [mul_right_comm t, ← aux]
  linarith only [hs]

/-- Shifting a fixed increment to the right increases the heat jump. -/
theorem heat_increment_mono (hL : 1 ≤ L) (ho : L ≤ H) (ht : 0 < t) :
    heat (L+t)-heat L ≤ heat (H+t) - heat H := by
  let f := fun y => heat (y+t) - heat y
  have hd (y : ℝ) (h : 1 ≤ y) : HasDerivAt f (heatSlope (y+t)-heatSlope y) y := by
    have hd₀ : HasDerivAt (fun z => heat (z+t)) (heatSlope (y+t)) y := by
      simpa only [mul_one] using ((heat_derivative (h.trans (le_add_of_nonneg_right ht.le))).comp y
        ((hasDerivAt_id' y).add_const t))
    exact hd₀.sub (heat_derivative h)
  have hf : StrictMonoOn f (Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun _ h =>
      (hd _ h).continuousAt.continuousWithinAt) ?_
    intro y hy
    have hy' : 1 ≤ y := interior_subset hy
    rw [(hd y hy').deriv]
    exact sub_pos.mpr (slope_increasing hy' (hy'.trans (le_add_of_nonneg_right ht.le))
      (lt_add_of_pos_right _ ht))
  exact hf.monotoneOn hL (hL.trans ho) ho

theorem heat_increment (hL : 1 ≤ L) (ht : 0 < t) :
    heat (1+t) ≤ heat (L+t) - heat L := by
  simpa only [heat_one,sub_zero] using heat_increment_mono (le_refl (1:ℝ)) hL ht

/-- A fraction between the crossing and one gives a feasible point at
that very rate. The chord handles the other two endpoint constraints. -/
theorem fit_above (h : Extent S L H) (ht : t ∈ Ioo (0 : ℝ) 1) (he : 0 ≤ crossing L H t) :
    Fits S L H (point L H t) t := by
  have h1 := chord_heat h.sonic h.order ht
  have h2 : 1/2 < t := by
    by_contra! hh
    have hm := crossing_strict h |>.monotoneOn ht.1.le
      (by norm_num : (0:ℝ) ≤ 1/2) hh
    exact (not_lt_of_ge (he.trans hm)) (crossing_negative h)
  refine ⟨h.interior (point_interior h.order ht),?_,?_⟩
  · rw [endpoints h.ends h.order.le,point]
    constructor <;> linarith only [mul_lt_mul_of_pos_right h2 (sub_pos.mpr h.order)]
  · rw [endpoints (heat_closure h) (positive_width h).le]
    exact ⟨by unfold crossing at he; linarith only [he], h1.le⟩

end

/-! ## Transfer from an inner interval -/
section
variable {L H P Q d e s x α : ℝ} {S : Set ℝ}

/-- The same fraction of both true widths is known to lie inside a
computable subinterval. Its endpoints need not be feasible shocks. -/
structure Retained (S : Set ℝ) (L H P Q α : ℝ) : Prop where
  extent : Extent S L H
  left : L ≤ P
  right : Q ≤ H
  strict : P < Q
  unit : α ∈ Icc (0 : ℝ) 1
  mach : α*(H-L) ≤ Q-P
  heatRange : α*(heat H-heat L) ≤ heat Q-heat P

theorem inner_extent (hL : 1 ≤ P) (ho : P < Q) : Extent (Icc P Q) P Q :=
  ⟨hL,ho,Ioo_subset_Icc_self,closure_Icc _ _⟩

theorem outer_distances (hl : L ≤ P) (hr : Q ≤ H) (hs : α*(H-L) ≤ Q-P)
    (he : e ≤ 1) (hx : Q-x ≤ e*(Q-P) ∧ x-P ≤ e*(Q-P)) :
    H-x ≤ (1-(1-e)*α)*(H-L) ∧ x-L ≤ (1-(1-e)*α)*(H-L) := by
  have h := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr he)
  constructor <;> linarith only [h,hl,hr,hx.1,hx.2]

theorem feasible_estimate (h : Retained S L H P Q α) (he : e ∈ Ioo (0:ℝ) 1)
    (hc : 0 ≤ crossing P Q e) :
    Fits S L H (point P Q e) (1-(1-e)*α) := by
  have hp := h.extent.sonic.trans h.left
  have hq := hp.trans h.strict.le
  have hu := hq.trans h.right
  have hi := inner_extent hp h.strict
  have a := fit_above hi he hc
  have b := point_interior h.strict he
  refine ⟨h.extent.interior ⟨h.left.trans_lt b.1,b.2.trans_le h.right⟩,?_,?_⟩
  · rw [endpoints h.extent.ends h.extent.order.le]
    exact outer_distances h.left h.right h.mach he.2.le
      ((endpoints hi.ends h.strict.le _ _).mp a.2.1)
  · rw [endpoints (heat_closure h.extent) (positive_width h.extent).le]
    exact outer_distances (heat_strict.monotoneOn h.extent.sonic hp h.left)
      (heat_strict.monotoneOn hq hu h.right) h.heatRange he.2.le
      ((endpoints (heat_closure hi) (positive_width hi).le _ _).mp a.2.2)

theorem necessary_rate (h : Retained S L H P Q α) (hd : 0 ≤ d)
    (hc : crossing P Q d ≤ 0) (f : Fits S L H x s) :
    d*α ≤ s := by
  by_contra! hs
  have h₁ : s*(H-L) < d*(Q-P) := by
    exact (mul_lt_mul_of_pos_right hs (sub_pos.mpr h.extent.order)).trans_le (by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left h.mach hd)
  have h₂ : s*(heat H-heat L) < d*(heat Q-heat P) :=
    (mul_lt_mul_of_pos_right hs (sub_pos.mpr (positive_width h.extent))).trans_le
      (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left h.heatRange hd)
  obtain ⟨hx,hh⟩ := fit_bounds h.extent f
  have hy : x < point P Q d := by
    unfold point at hx ⊢
    linarith only [hx,h₁,h.left]
  have hx1 := h.extent.sonic.trans (contained h.extent f.1).1
  have hc' := heat_strict hx1 (hx1.trans hy.le) hy
  have hq := (h.extent.sonic.trans h.left).trans h.strict.le
  have hm := heat_strict.monotoneOn hq (hq.trans h.right) h.right
  unfold crossing at hc
  linarith only [hc,hc',h₂,hm,hh]

theorem point_mono {u v : ℝ} (hl : L ≤ P) (hr : H ≤ Q) (ho : P ≤ Q)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : u ≤ v) : point L H u ≤ point P Q v := by
  unfold point
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu.2),
    mul_le_mul_of_nonneg_left hr hu.1,mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr ho)]

end

/-! ## Dyadic bracketing in the rate variable -/
section
def trialPoint (L H t : ℚ) := L+t*(H-L)
def trialCrossing (P Q t : ℚ) :=
  trialHeat (trialPoint P Q t) - trialHeat Q + t*(trialHeat Q-trialHeat P)

def rateStep (P Q : ℚ) (b : ℚ × ℚ) :=
  let m := center b
  if trialCrossing P Q m ≤ 0 then (m,b.2) else (b.1,m)

def rateBisect (P Q : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1/2,3/4)
  | n+1 => rateStep P Q (rateBisect P Q n)

theorem point_cast (L H t : ℚ) : (trialPoint L H t : ℝ) = point L H t := by
  simp [trialPoint,point]

theorem crossing_cast (P Q t : ℚ) : (trialCrossing P Q t : ℝ) = crossing P Q t := by
  simp [trialCrossing,crossing,heat_cast,point_cast]

structure RateBracket (P Q : ℝ) (b : ℚ × ℚ) : Prop where
  low : 1/2 ≤ (b.1 : ℝ)
  high : (b.2 : ℝ) ≤ 3/4
  order : (b.1 : ℝ) < b.2
  left : crossing P Q b.1 ≤ 0
  right : 0 ≤ crossing P Q b.2

variable {P Q : ℚ} {b : ℚ × ℚ}

theorem rate_step (h : RateBracket P Q b) : RateBracket P Q (rateStep P Q b) := by
  have hm : (center b : ℝ) ∈ Ioo (b.1 : ℝ) b.2 := by
    rw [center_cast,mem_Ioo]
    constructor <;> linarith only [h.order]
  unfold rateStep
  dsimp only
  split_ifs with ht
  · have z := (Rat.cast_le (K := ℝ)).mpr ht
    rw [crossing_cast,Rat.cast_zero] at z
    exact ⟨h.low.trans hm.1.le,h.high,hm.2,z,h.right⟩
  · have z := (Rat.cast_le (K := ℝ)).mpr (le_of_not_ge ht)
    rw [crossing_cast,Rat.cast_zero] at z
    exact ⟨h.low,hm.2.le.trans h.high,hm.1,h.left,z⟩

theorem rate_bisect_spec (hP : (1 : ℝ) ≤ P) (hQ : (P : ℝ) < Q) (n : ℕ) :
    RateBracket P Q (rateBisect P Q n) := by
  induction n with
  | zero =>
    have h := inner_extent hP hQ
    have he : threshold ≤ 3/4 := by linarith only [threshold_bounds.2]
    have hu : 0 ≤ threshold := by linarith only [threshold_bounds.1]
    have hm := (crossing_strict h).monotoneOn hu (hu.trans he) he
    rw [rateBisect]
    refine ⟨by norm_num,by norm_num,by norm_num,?_,?_⟩
    · simpa using (crossing_negative h).le
    · simpa using (crossing_positive h).le.trans hm
  | succ n ih => exact rate_step ih

theorem rate_width (P Q : ℚ) (n : ℕ) :
    (rateBisect P Q n).2 - (rateBisect P Q n).1 = (1/4) / 2^n := by
  induction n with
  | zero => norm_num [rateBisect]
  | succ n ih =>
    rw [rateBisect,pow_succ,div_mul_eq_div_div,← ih,rateStep]
    split_ifs <;> simp only [center] <;> ring

end

/-! ## Mach and heat fractions retained by the inner interval -/
section
variable {S : Set ℝ} {L H : ℝ} {p q : ℚ × ℚ}

def retainedFraction (p q : ℚ × ℚ) : ℚ :=
  min ((q.1-p.2)/(q.2-p.1)) ((trialHeat q.1-trialHeat p.2)/(trialHeat q.2-trialHeat p.1))

theorem retained_cast (p q : ℚ × ℚ) :
    (retainedFraction p q : ℝ) =
      min (((q.1:ℝ)-p.2)/(q.2-p.1 : ℝ))
        ((heat q.1-heat p.2)/(heat q.2-heat p.1)) := by
  simp [retainedFraction,heat_cast]

theorem retained_spec (h : Extent S L H) (hp : Brackets L p) (hq : Brackets H q)
    (ho : p.2 < q.1) :
    Retained S L H p.2 q.1 (retainedFraction p q) := by
  have hi : (p.2:ℝ) < q.1 := by exact_mod_cast ho
  have h₁ := h.sonic.trans hp.high
  have h₂ := h₁.trans hi.le
  have h₃ := h₂.trans (hq.low.trans hq.high)
  have hv := hp.low.trans (h.order.le.trans hq.high)
  have hv' := hp.low.trans_lt (h.order.trans_le hq.high)
  have hm := heat_strict.monotoneOn
  have he := heat_strict hp.sonic h₃ hv'
  have he' := heat_strict h₁ h₂ hi
  have e : 0 ≤ (retainedFraction p q:ℝ) := by
    rw [retained_cast]
    exact le_min (div_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr hv))
      (div_nonneg (sub_nonneg.mpr he'.le) (sub_nonneg.mpr he.le))
  have b : (retainedFraction p q:ℝ) ≤ ((q.1:ℝ)-p.2)/(q.2-p.1 : ℝ) :=
    (retained_cast _ _).le.trans (min_le_left _ _)
  have c : (retainedFraction p q:ℝ) ≤ (heat q.1-heat p.2)/(heat q.2-heat p.1) :=
    (retained_cast _ _).le.trans (min_le_right _ _)
  refine ⟨h,hp.high,hq.low,hi,⟨e,b.trans ?_⟩,?_,?_⟩
  · rw [div_le_iff₀ (sub_pos.mpr hv'),one_mul]
    exact sub_le_sub (hq.low.trans hq.high) (hp.low.trans hp.high)
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub hq.high hp.low) e).trans
      ((le_div_iff₀ (sub_pos.mpr hv')).mp b)
  · have h₀ := h.sonic.trans h.order.le
    exact (mul_le_mul_of_nonneg_left
      (sub_le_sub (hm h₀ h₃ hq.high) (hm hp.sonic h.sonic hp.low)) e).trans
      ((le_div_iff₀ (sub_pos.mpr he)).mp c)

end

/-! ## The fixed-count certificate -/
/-- All three outputs use rational arithmetic. The first two enclose
the exact optimum. The last coordinate is a feasible estimate. -/
structure JointCertificate where
  rate : ℚ × ℚ
  optimal : ℚ × ℚ
  estimate : ℚ
  deriving DecidableEq, Repr

def makeJoint (p q b : ℚ × ℚ) : JointCertificate :=
  let α := retainedFraction p q
  let t := b.1*α
  let s := 1-(1-b.2)*α
  ⟨(t,s),(trialPoint p.1 q.1 t,trialPoint p.2 q.2 s),trialPoint p.2 q.1 b.2⟩

/-- None distinguishes no certified output from a returned estimate.
For valid data, only strict separation is used as a stopping test. -/
def issueJoint (a b l u : ℚ) (n : ℕ) : Option JointCertificate :=
  let p := bisect b l n
  let q := bisect a u n
  if 0 ≤ a ∧ a ≤ b ∧ l ≤ u ∧ 1/2 < u ∧ p.2 < q.1 then
    some (makeJoint p q (rateBisect p.2 q.1 n))
  else none

structure JointGuarantee (S : Set ℝ) (L H : ℝ) (c : JointCertificate) : Prop where
  extent : Extent S L H
  interior : (c.estimate : ℝ) ∈ Ioo L H
  fit : Fits S L H c.estimate c.rate.2
  necessary : ∀ x r, Fits S L H x r → (c.rate.1:ℝ) ≤ r
  estimate_inside : Brackets c.estimate c.optimal
  optimal : ∃ r, IsLeast (allowed S L H) r ∧ r ∈ Icc (c.rate.1:ℝ) c.rate.2 ∧
    Brackets (point L H r) c.optimal ∧ (∀ x, Fits S L H x r ↔ x = point L H r)

section

variable {S : Set ℝ} {L H : ℝ} {p q b : ℚ × ℚ}

theorem make_joint_spec (h : Extent S L H) (hp : Brackets L p) (hq : Brackets H q)
    (ho : p.2 < q.1) (hB : RateBracket p.2 q.1 b) :
    JointGuarantee S L H (makeJoint p q b) := by
  have ht := retained_spec h hp hq ho
  have he : (b.2:ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith only [hB.low,hB.order],by linarith only [hB.high]⟩
  have hd : (b.1:ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith only [hB.low],hB.order.trans he.2⟩
  let t : ℝ := b.1 * (retainedFraction p q : ℝ)
  let s : ℝ := 1-(1-(b.2:ℝ))*(retainedFraction p q:ℝ)
  have hs : (b.2:ℝ) ≤ s := by
    unfold s
    linarith only [mul_le_mul_of_nonneg_left ht.unit.2 (sub_nonneg.mpr he.2.le)]
  have ht' : t ≤ (b.2:ℝ) := (mul_le_of_le_one_right hd.1.le ht.unit.2).trans hB.order.le
  have hU : t ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hd.1.le ht.unit.1,ht'.trans he.2.le⟩
  have hL : 1 ≤ point p.1 q.1 t :=
    hp.sonic.trans (point_mem ((hp.low.trans hp.high).trans ht.strict.le) hU).1
  have hI := point_interior ht.strict he
  have hF := feasible_estimate ht he hB.right
  have hN : ∀ x r, Fits S L H x r → t ≤ r :=
    fun _ _ hf => necessary_rate ht hd.1.le hB.left hf
  have hT : ((makeJoint p q b).rate.1 : ℝ) = t := by simp [makeJoint,t]
  have hS : ((makeJoint p q b).rate.2 : ℝ) = s := by simp [makeJoint,s]
  have hY : ((makeJoint p q b).estimate:ℝ) = point p.2 q.1 b.2 := point_cast _ _ _
  have hX : ((makeJoint p q b).optimal.1:ℝ) = point p.1 q.1 t :=
    (point_cast _ _ _).trans (congrArg _ hT)
  have hZ : ((makeJoint p q b).optimal.2:ℝ) = point p.2 q.2 s :=
    (point_cast _ _ _).trans (congrArg _ hS)
  refine ⟨h,?_,?_,?_,?_,?_⟩
  · rw [hY]
    exact ⟨hp.high.trans_lt hI.1,hI.2.trans_le hq.low⟩
  · rw [hY,hS]
    exact hF
  · rw [hT]
    exact hN
  · rw [hY]
    refine ⟨hL.trans hX.ge,?_,?_⟩
    · rw [hX]
      exact point_mono (hp.low.trans hp.high) le_rfl ht.strict.le hU ht'
    · rw [hZ]
      exact point_mono le_rfl (hq.low.trans hq.high) (ht.strict.le.trans (hq.low.trans hq.high))
        (Ioo_subset_Icc_self he) hs
  obtain ⟨r,hr,hr',hc,ha,hb⟩ := joint h
  have hv := fit_at_root h (by linarith : 0 ≤ r) hc le_rfl
  have htr := hN _ _ hv
  have hrs : r ≤ s := (ha s).mp ⟨_,hF⟩
  have hur : r ∈ Icc (0:ℝ) 1 := ⟨hU.1.trans htr,hr'.le.trans threshold_unit.2.le⟩
  rw [hT,hS]
  refine ⟨r,least_rate h hur.1 hc,⟨htr,hrs⟩,⟨hL.trans hX.ge,?_,?_⟩,hb⟩
  · rw [hX]
    exact point_mono hp.low hq.low h.order.le hU htr
  · rw [hZ]
    exact point_mono hp.high hq.high (ht.strict.le.trans (hq.low.trans hq.high)) hur hrs

end

theorem issue_spec {a b l u : ℚ} {n : ℕ} {c : JointCertificate}
    (h : issueJoint a b l u n = some c) :
    JointGuarantee (candidates a b l u) (recover b l) (recover a u) c := by
  unfold issueJoint at h
  dsimp only at h
  split_ifs at h with hv
  · obtain ⟨ha,hab,hlu,hu,ho⟩ := hv
    have h₁ : (0:ℝ) ≤ a := by exact_mod_cast ha
    have h₂ : (a:ℝ) ≤ b := by exact_mod_cast hab
    have h₃ : (l:ℝ) ≤ u := by exact_mod_cast hlu
    have h₄ : (1:ℝ)/2 < u := by simpa using (Rat.cast_lt (K := ℝ)).mpr hu
    have hp := bisect_spec (ha.trans hab) l n
    have hq := bisect_spec ha u n
    have hi := (Rat.cast_lt (K := ℝ)).mpr ho
    have h₅ := hp.high.trans_lt (hi.trans_le hq.low)
    rw [← Option.some.inj h]
    exact make_joint_spec (extent_of_response h₁ h₂ h₃ h₄ h₅) hp hq ho
      (rate_bisect_spec (hp.sonic.trans (hp.low.trans hp.high)) hi n)

/-! ## A lower Mach span from data alone -/
/-- Inputs with a nonempty, nonsingleton set of feasible shocks. -/
structure Spread (a b l u : ℚ) : Prop where
  nonnegative : 0 ≤ a
  ordered : a ≤ b
  readings : l ≤ u
  sonic : 1/2 < u
  spread : l < u ∨ a < b

def slopeCap (k u : ℚ) := 4*(1+u)/3+k*(2*(1+u)^2/3)
def nearPoint (a u : ℚ) := 1+(u-1/2)/slopeCap a u
def gapFloor (a b l u : ℚ) :=
  (u-max (1/2) l+(b-a)*trialHeat (nearPoint a u))/slopeCap b u

section
variable {a b l u : ℚ}

theorem slope_cap_pos (ha : 0 ≤ a) (hu : 1/2 < u) :
    0 < (slopeCap a u : ℝ) := by
  have hu' : 0 < u := by linarith
  exact_mod_cast (show 0 < slopeCap a u by unfold slopeCap; positivity)

theorem recover_upper (ha : 0 ≤ a) (hu : 1/2 < u) :
    recover a u ≤ 1 + (u:ℝ) := by
  simpa only [bisect,span,if_pos hu,Rat.cast_add,Rat.cast_one] using (bisect_spec ha u 0).high

theorem near_spec (ha : 0 ≤ a) (hu : 1/2 < u) :
    1 < (nearPoint a u:ℝ) ∧ (nearPoint a u:ℝ) ≤ recover a u := by
  have hu' : (1:ℝ)/2 < u := by simpa using (Rat.cast_lt (K := ℝ)).mpr hu
  have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha
  have hs := slope_cap_pos ha hu
  obtain ⟨hr,he⟩ := recover_spec ha' hu'
  have hm := (secant ha' (le_refl (1:ℝ)) le_rfl hr.le (recover_upper ha hu)).2
  rw [response_one,he] at hm
  simp only [nearPoint,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat]
  refine ⟨lt_add_of_pos_right _ (div_pos (sub_pos.mpr hu') hs),?_⟩
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ hs,mul_comm]
  simpa [slopeCap] using hm

theorem gap_spec (h : Spread a b l u) :
    let g := (gapFloor a b l u:ℝ)
    0 < g ∧ g ≤ recover a u - recover b l ∧
      0 < heat (1+g) ∧ heat (1+g) ≤ heat (recover a u)-heat (recover b l) := by
  have ha : (0:ℝ) ≤ a := by exact_mod_cast h.nonnegative
  have hab : (a:ℝ) ≤ b := by exact_mod_cast h.ordered
  have hlu : (l:ℝ) ≤ u := by exact_mod_cast h.readings
  have hu : (1:ℝ)/2 < u := by simpa using (Rat.cast_lt (K := ℝ)).mpr h.sonic
  have hb := ha.trans hab
  obtain ⟨hL,eL⟩ := recover_clipped hb l
  obtain ⟨hH,eH⟩ := recover_spec ha hu
  have hs := slope_cap_pos (h.nonnegative.trans h.ordered) h.sonic
  obtain ⟨hn,hn'⟩ := near_spec h.nonnegative h.sonic
  have hp := heat_pos hn
  have hm := heat_strict.monotoneOn hn.le hH.le hn'
  have hgap : 0 < (u:ℝ)-max (1/2) (l:ℝ) + ((b:ℝ)-a)*heat (nearPoint a u) := by
    rcases h.spread with e | e
    · have hh : (l:ℝ) < u := by exact_mod_cast e
      exact add_pos_of_pos_of_nonneg (sub_pos.mpr (max_lt hu hh))
        (mul_nonneg (sub_nonneg.mpr hab) hp.le)
    · have hh : (a:ℝ) < b := by exact_mod_cast e
      exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (max_le hu.le hlu))
        (mul_pos (sub_pos.mpr hh) hp)
  have hsec := (secant hb (le_refl (1:ℝ)) hL (corner_order ha hab hlu hu)
    (recover_upper h.nonnegative h.sonic)).2
  have eq : response b (recover a u) = (u:ℝ) + ((b:ℝ)-a)*heat (recover a u) := by
    unfold response at eH ⊢
    linarith only [eH]
  rw [eq,eL] at hsec
  have hg : 0 < (gapFloor a b l u:ℝ) := by
    simpa only [gapFloor,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_max,
      Rat.cast_mul,heat_cast,Rat.cast_one,Rat.cast_ofNat] using div_pos hgap hs
  have hw : (gapFloor a b l u:ℝ) ≤ recover a u - recover b l := by
    simp only [gapFloor,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_max,
      Rat.cast_mul,heat_cast,Rat.cast_one,Rat.cast_ofNat]
    rw [div_le_iff₀ hs]
    simp only [slopeCap,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,
      Rat.cast_one,Rat.cast_pow]
    linarith only [hsec,mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hab)]
  have h1 := hL.trans (le_add_of_nonneg_right hg.le)
  have h2 := heat_strict.monotoneOn h1 hH.le (by linarith only [hw] :
    recover b l + (gapFloor a b l u:ℝ) ≤ recover a u)
  exact ⟨hg,hw,heat_pos (lt_add_of_pos_right _ hg),
    (heat_increment hL hg).trans (sub_le_sub_right h2 _)⟩

theorem spread_iff (ha : 0 ≤ a) (hab : a ≤ b) (hlu : l ≤ u) (hu : 1/2 < u) :
    Spread a b l u ↔ recover b l < recover a u := by
  refine ⟨fun h => sub_pos.mp ((gap_spec h).1.trans_le (gap_spec h).2.1),
    fun hr => ⟨ha,hab,hlu,hu,?_⟩⟩
  rcases hlu.eq_or_lt with rfl|hh
  · rcases hab.eq_or_lt with rfl|hh
    · exact (lt_irrefl _ hr).elim
    · exact .inr hh
  · exact .inl hh

end

/-! ## Avoiding division by a small heat span in the iteration count -/
section

/-- The cubic fraction remains valid for a subinterval translated
anywhere in the original range. No derivative is divided out. -/
theorem heat_fraction {L H P Q : ℝ} (hl : 1 ≤ L)
    (h₁ : L ≤ P) (ho : P < Q) (h₂ : Q ≤ H) :
    ((Q-P)/(H-L))^3 ≤ (heat Q-heat P)/(heat H-heat L) := by
  have hw := h₁.trans_lt (ho.trans_le h₂)
  have hv := heat_strict hl (hl.trans hw.le) hw
  let t := (Q-P)/(H-L)
  have ht : 0 < t := div_pos (sub_pos.mpr ho) (sub_pos.mpr hw)
  have hu : t ≤ 1 := (div_le_one (sub_pos.mpr hw)).mpr (sub_le_sub h₂ h₁)
  have e : point L H t = L + (Q-P) := by
    rw [point,div_mul_cancel₀ _ (sub_pos.mpr hw).ne']
  rw [le_div_iff₀ (sub_pos.mpr hv)]
  have hg : t^3*(heat H-heat L) ≤ heat (point L H t)-heat L := by
    rcases hu.eq_or_lt with ht'|ht'
    · rw [ht']
      simp [point]
    exact (cubic_below hl hw ⟨ht,ht'⟩).le
  have hm := heat_increment_mono hl h₁ (sub_pos.mpr ho)
  rw [e] at hg
  rw [add_sub_cancel] at hm
  exact hg.trans hm

variable {p q : ℚ × ℚ} {L H : ℝ}

theorem retained_cubic (hp : Brackets L p) (hq : Brackets H q)
    (ho : p.2 < q.1) :
    (((q.1:ℝ)-p.2)/(q.2-p.1 : ℝ))^3 ≤ retainedFraction p q := by
  have h₁ := hp.low.trans hp.high
  have h₂ := hq.low.trans hq.high
  have hi : (p.2:ℝ) < q.1 := by exact_mod_cast ho
  have h₃ := sub_pos.mpr (h₁.trans_lt (hi.trans_le h₂))
  have h₄ := (div_le_one h₃).mpr (sub_le_sub h₂ h₁)
  rw [retained_cast]
  exact le_min (pow_le_of_le_one (div_nonneg (sub_nonneg.mpr hi.le) h₃.le) h₄
      (by decide : 3 ≠ 0)) (heat_fraction hp.sonic h₁ hi h₂)

/-- A linear loss bound charges only Mach endpoint uncertainties,
even when the heat span collapses cubically near Mach one. -/
theorem loss_bound (hp : Brackets L p) (hq : Brackets H q)
    (ho : p.2 < q.1) :
    (1-(retainedFraction p q:ℝ))*((q.2:ℝ)-p.1) ≤
      3*(((p.2:ℝ)-p.1)+((q.2:ℝ)-q.1)) := by
  have hi : (p.2:ℝ) < q.1 := by exact_mod_cast ho
  have hv := sub_pos.mpr ((hp.low.trans hp.high).trans_lt (hi.trans_le (hq.low.trans hq.high)))
  let t := ((q.1:ℝ)-p.2)/(q.2-p.1:ℝ)
  have ht : 0 < t := div_pos (sub_pos.mpr hi) hv
  have hα : t^3 ≤ retainedFraction p q := retained_cubic hp hq ho
  have h : 1-(retainedFraction p q:ℝ) ≤ 3*(1-t) := by
    linarith only [hα,mul_nonneg (sq_nonneg (1-t)) (show 0 ≤ t+2 by linarith)]
  apply (mul_le_mul_of_nonneg_right h hv.le).trans
  rw [mul_assoc,sub_mul,one_mul,show t*((q.2:ℝ)-p.1) = (q.1:ℝ)-p.2 from
      div_mul_cancel₀ _ hv.ne']
  linarith only

end

/-! ## Width identities and estimates -/
section

variable {S : Set ℝ} {L H : ℝ} {p q : ℚ × ℚ}

/-- The normalized interval width can also be checked directly. -/
theorem rate_span (p q : ℚ × ℚ) (n : ℕ) :
    let c := makeJoint p q (rateBisect p.2 q.1 n)
    c.rate.2-c.rate.1 =
      1-retainedFraction p q + (1/4)/2^n * retainedFraction p q := by
  dsimp only [makeJoint]
  rw [← rate_width p.2 q.1 n]
  ring

theorem point_spread {L H A B C D t s e : ℝ}
    (h₁ : A ≤ B) (h₂ : C ≤ D) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ≤ s) (h : (s-t)*(D-A) ≤ e)
    (hl : L = point A C t) (hu : H = point B D s) :
    H-L ≤ (B-A)+(D-C)+e := by
  rw [hl,hu,point,point]
  linarith only [h,mul_nonneg hs.1 (sub_nonneg.mpr h₁),
    mul_nonneg (sub_nonneg.mpr (ht.trans hs.2)) (sub_nonneg.mpr h₂)]

theorem unscaled_widths (h : Extent S L H) (hp : Brackets L p) (hq : Brackets H q)
    (ho : p.2 < q.1) (n : ℕ) :
    let c := makeJoint p q (rateBisect p.2 q.1 n)
    let w := (q.2:ℝ)-p.1
    let z := ((p.2:ℝ)-p.1)+((q.2:ℝ)-q.1)
    ((c.rate.2:ℝ)-c.rate.1)*w ≤ 3*z+(1/4)/2^n*w ∧
      (c.optimal.2:ℝ)-c.optimal.1 ≤ 4*z+(1/4)/2^n*w := by
  let b := rateBisect p.2 q.1 n
  let c := makeJoint p q b
  let w := (q.2:ℝ)-p.1
  let z := ((p.2:ℝ)-p.1)+((q.2:ℝ)-q.1)
  have hv : 0 < w := sub_pos.mpr (hp.low.trans_lt (h.order.trans_le hq.high))
  have ht := retained_spec h hp hq ho
  have hs := rate_bisect_spec (h.sonic.trans hp.high) ht.strict n
  have ha := make_joint_spec h hp hq ho hs
  have hα : (retainedFraction p q : ℝ) ≤ 1 := ht.unit.2
  have hβ : ((c.rate.2:ℝ)-c.rate.1)*w ≤ 3*z+(1/4)/2^n*w := by
    have hw : (c.rate.2:ℝ)-c.rate.1 =
        1-(retainedFraction p q:ℝ)+(1/4)/2^n*(retainedFraction p q:ℝ) := by
      have ht := congrArg (fun x : ℚ => (x:ℝ)) (rate_span p q n)
      simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_add,Rat.cast_div,
        Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using ht
    rw [hw,add_mul]
    exact add_le_add (loss_bound hp hq ho) (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hα) hv.le)
  refine ⟨hβ,?_⟩
  have hr : (c.rate.1:ℝ) ≤ c.rate.2 := ha.necessary _ _ ha.fit
  have hm : (c.rate.2:ℝ) ∈ Icc (0:ℝ) 1 := by
    have he : (b.2 : ℝ) ≤ 1 := by dsimp [b]; linarith only [hs.high]
    have hd : 0 ≤ (b.1:ℝ) := by dsimp [b]; linarith only [hs.low]
    refine ⟨le_trans ?_ hr,?_⟩
    · simp only [c,makeJoint,Rat.cast_mul]
      exact mul_nonneg hd ht.unit.1
    simp only [c,makeJoint,Rat.cast_sub,Rat.cast_one,Rat.cast_mul]
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr he) ht.unit.1)
  have hy : (c.optimal.2:ℝ)-c.optimal.1 ≤ z+(3*z+(1/4)/2^n*w) :=
    point_spread (hp.low.trans hp.high) (hq.low.trans hq.high) hm hr hβ
      (point_cast _ _ _) (point_cast _ _ _)
  change (c.optimal.2:ℝ)-c.optimal.1 ≤ 4*z+(1/4)/2^n*w
  linarith only [hy]

theorem bisect_top (k d : ℚ) (n : ℕ) :
    (bisect k d n).2 ≤ 1 + span d := by
  have h (m : ℕ) : (bisect k d m).1 ≤ (bisect k d m).2 := by
    apply sub_nonneg.mp
    rw [bisect_width]
    have hs : 0 ≤ span d := by unfold span; split <;> linarith
    positivity
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [bisect,halve]
    split_ifs
    · exact ih
    · simp only [center]
      linarith only [h n,ih]

end

/-! ## Computable constants -/
/-- Data-only constants multiplying 2^(-n) in the three width estimates. -/
def rateCost (a b l u : ℚ) := 3*(span l+span u)/gapFloor a b l u+1/4
def machCost (l u : ℚ) := 4*(span l+span u)+u/4
def heatCost (l u : ℚ) := 2*(1+u)^2/3 * machCost l u
def jointCost (a b l u : ℚ) := max (rateCost a b l u) (max (machCost l u) (heatCost l u))

section
variable {a b l u : ℚ}

theorem spans_nonneg (l u : ℚ) : 0 ≤ (span l:ℝ)+span u := by
  have h (d : ℚ) : (0:ℝ) ≤ span d := by
    have hh : 0 ≤ span d := by unfold span; split <;> linarith
    exact_mod_cast hh
  exact add_nonneg (h l) (h u)

theorem total_width (a b l u : ℚ) (n : ℕ) :
    let p := bisect b l n
    let q := bisect a u n
    ((p.2:ℝ)-p.1)+((q.2:ℝ)-q.1) = ((span l:ℝ)+span u)/2^n := by
  have hw (k d : ℚ) : ((bisect k d n).2:ℝ)-(bisect k d n).1 = (span d:ℝ)/2^n :=
    by exact_mod_cast bisect_width k d n
  dsimp only
  rw [add_div,hw,hw]

theorem separated (h : Spread a b l u) {n : ℕ}
    (hc : rateCost a b l u / 2^n < 1) :
    (bisect b l n).2 < (bisect a u n).1 := by
  have hC : (rateCost a b l u:ℝ) / 2^n < 1 := by exact_mod_cast hc
  rw [div_lt_one (by positivity)] at hC
  simp only [rateCost,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat] at hC
  have hG := gap_spec h
  have hw : ((span l:ℝ)+span u)/2^n < gapFloor a b l u := by
    have hc' : 3*((span l:ℝ)+span u)/(gapFloor a b l u:ℝ) < 2^n := by linarith only [hC]
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ hG.1).mp hc',spans_nonneg l u]
  have hp := bisect_spec (h.nonnegative.trans h.ordered) l n
  have hq := bisect_spec h.nonnegative u n
  apply (Rat.cast_lt (K := ℝ)).mp
  linarith only [total_width a b l u n,hw,hG.2.1,hp.low,hq.high]

theorem budget_rate {D W z R : ℝ} (hd : 0 < D) (hg : 0 < z) (hw : z ≤ W)
    {A : ℝ} (ha : 0 ≤ A) (hr : R*W ≤ 3*(A/D)+(1/4)/D*W) :
    R ≤ (3*A/z+1/4)/D := by
  have hm := mul_le_mul_of_nonneg_left hw (show 0 ≤ 3*A/z by positivity)
  rw [div_mul_cancel₀ _ hg.ne'] at hm
  refine le_of_mul_le_mul_right (hr.trans ?_) (hg.trans_le hw)
  rw [add_div,add_mul]
  refine add_le_add ?_ le_rfl
  rw [div_mul_eq_mul_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hm hd.le

theorem budget_mach {D W U z : ℝ} (hd : 0 < D) (hw : W ≤ U)
    {A : ℝ} (h : z ≤ 4*(A/D)+(1/4)/D*W) :
    z ≤ (4*A+U/4)/D := by
  refine h.trans ?_
  rw [add_div,← mul_div_assoc]
  refine add_le_add le_rfl ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [hw]) hd.le

end

/-! ## A priori bounds for any successful certificate -/
structure WidthBounds (a b l u : ℚ) (n : ℕ) (c : JointCertificate) : Prop where
  rate : c.rate.2 - c.rate.1 ≤ rateCost a b l u / 2^n
  mach : c.optimal.2 - c.optimal.1 ≤ machCost l u / 2^n
  heat : trialHeat c.optimal.2 - trialHeat c.optimal.1 ≤ heatCost l u / 2^n

section
variable {a b l u : ℚ} {n : ℕ} {c : JointCertificate}

theorem issue_widths (h : Spread a b l u) (e : issueJoint a b l u n = some c) :
    WidthBounds a b l u n c := by
  let p := bisect b l n
  let q := bisect a u n
  let y := rateBisect p.2 q.1 n
  have hv := issue_spec e
  have hp := bisect_spec (h.nonnegative.trans h.ordered) l n
  have hq := bisect_spec h.nonnegative u n
  unfold issueJoint at e
  dsimp only at e
  split_ifs at e with hc
  have ho : p.2 < q.1 := hc.2.2.2.2
  have he : makeJoint p q y = c := Option.some.inj e
  have hW := unscaled_widths hv.extent hp hq ho n
  change (( _ : ℝ) ≤ _ ∧ ( _ : ℝ) ≤ _) at hW
  have hG := gap_spec h
  have hD : 0 < (2:ℝ)^n := by positivity
  have hgap : (gapFloor a b l u:ℝ) ≤ (q.2:ℝ)-p.1 :=
    hG.2.1.trans (sub_le_sub hq.high hp.low)
  have ht : (q.2:ℝ) ≤ 1+(u:ℝ) := by
    have hy := bisect_top a u n
    rw [span,if_pos h.sonic] at hy
    exact_mod_cast hy
  have hw : (q.2:ℝ)-p.1 ≤ (u:ℝ) := by
    have hl : (1:ℝ) ≤ p.1 := hp.sonic
    linarith only [ht,hl]
  have hz : ((p.2:ℝ)-p.1)+((q.2:ℝ)-q.1) = ((span l:ℝ)+span u)/2^n :=
    total_width a b l u n
  rw [← he] at hv ⊢
  have hwa := budget_rate hD hG.1 hgap (spans_nonneg l u)
    (R:=((makeJoint p q y).rate.2:ℝ)-(makeJoint p q y).rate.1)
    (by rw [← hz];exact hW.1)
  have hwm := budget_mach hD hw (A:=(span l:ℝ)+span u)
    (z:=((makeJoint p q y).optimal.2:ℝ)-(makeJoint p q y).optimal.1)
    (by rw [← hz];exact hW.2)
  refine ⟨?_,?_,?_⟩
  · apply (Rat.cast_le (K := ℝ)).mp
    simpa only [rateCost,Rat.cast_sub,Rat.cast_div,Rat.cast_add,Rat.cast_mul,
      Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using hwa
  · apply (Rat.cast_le (K := ℝ)).mp
    simpa only [machCost,Rat.cast_sub,Rat.cast_div,Rat.cast_add,Rat.cast_mul,
      Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] using hwm
  have hS := hv.estimate_inside
  have hi : (p.2:ℝ) < q.1 := by exact_mod_cast ho
  have hb := rate_bisect_spec (hp.sonic.trans (hp.low.trans hp.high)) hi n
  have hh : (y.2:ℝ) ≤ 1 := hb.high.trans (by norm_num)
  have hα : (0:ℝ) ≤ retainedFraction p q := (retained_spec hv.extent hp hq ho).unit.1
  have hhu : ((makeJoint p q y).optimal.2:ℝ) ≤ 1+(u:ℝ) := by
    apply le_trans _ ht
    simp only [makeJoint,point_cast,point,Rat.cast_sub,Rat.cast_one,Rat.cast_mul]
    have ho' : (p.2:ℝ) ≤ q.2 := hi.le.trans (hq.low.trans hq.high)
    have hk := mul_nonneg (mul_nonneg (sub_nonneg.mpr hh) hα) (sub_nonneg.mpr ho')
    linarith only [hk]
  have heh := (heat_secant hS.sonic (hS.low.trans hS.high) hhu).2.trans
    (mul_le_mul_of_nonneg_left hwm (by positivity))
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_sub,heat_cast,heat_cast,Rat.cast_div,heatCost,Rat.cast_mul,
    mul_div_assoc]
  simpa only [machCost,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_one,
    Rat.cast_ofNat,Rat.cast_pow] using heh

end

/-! ## A finite count for a prescribed tolerance -/
/-- A finite count from rational inputs alone. For positive tolerance,
the comparison is against both the desired precision and one. -/
def jointSteps (a b l u ε : ℚ) :=
  Nat.log2 ⌊jointCost a b l u / min 1 ε⌋₊ + 1

def solveJoint (a b l u ε : ℚ) : Option JointCertificate :=
  if 0 < ε then issueJoint a b l u (jointSteps a b l u ε) else none

structure Precision (c : JointCertificate) (ε : ℚ) : Prop where
  rate : c.rate.2 - c.rate.1 < ε
  mach : c.optimal.2 - c.optimal.1 < ε
  heat : trialHeat c.optimal.2 - trialHeat c.optimal.1 < ε

section
variable {a b l u ε : ℚ} {n : ℕ} {c : JointCertificate}

theorem enough_steps (hε : 0 < ε) (hn : jointSteps a b l u ε ≤ n) :
    jointCost a b l u / 2^n < min 1 ε := by
  let N := ⌊jointCost a b l u / min 1 ε⌋₊
  have hlog : N.log2 < n := hn
  have hp : N < 2^n := by
    by_cases e : N = 0
    · rw [e]; positivity
    exact (Nat.log2_lt e).mp hlog
  have ht : jointCost a b l u / min 1 ε < (2:ℚ)^n := by
    simpa using (Nat.lt_of_floor_lt (a:=jointCost a b l u / min 1 ε) hp)
  rw [div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ (lt_min one_pos hε)).mp ht

theorem precision_of_widths (hw : WidthBounds a b l u n c)
    (hc : jointCost a b l u / 2^n < ε) :
    Precision c ε := by
  have h₁ : rateCost a b l u ≤ jointCost a b l u := le_max_left _ _
  have h₂ : max (machCost l u) (heatCost l u) ≤ jointCost a b l u := le_max_right _ _
  have hu {x : ℚ} (hx : x ≤ jointCost a b l u) :=
    (div_le_div_of_nonneg_right hx (by positivity : (0:ℚ) ≤ 2^n)).trans_lt hc
  exact ⟨hw.rate.trans_lt (hu h₁),hw.mach.trans_lt (hu ((le_max_left _ _).trans h₂)),
    hw.heat.trans_lt (hu ((le_max_right _ _).trans h₂))⟩

theorem spread_of_issue (e : issueJoint a b l u n = some c) :
    Spread a b l u := by
  have hv := (issue_spec e).extent.order
  unfold issueJoint at e
  dsimp only at e
  split_ifs at e with ht
  obtain ⟨ha,hab,hlu,hu,_⟩ := ht
  exact (spread_iff ha hab hlu hu).mpr hv

theorem finite_joint (h : Spread a b l u) (hε : 0 < ε)
    (hn : jointSteps a b l u ε ≤ n) :
    ∃ c, issueJoint a b l u n = some c ∧
      JointGuarantee (candidates a b l u) (recover b l) (recover a u) c ∧ Precision c ε := by
  have hd := enough_steps hε hn
  have h₁ : rateCost a b l u ≤ jointCost a b l u := le_max_left _ _
  have hsep := separated h ((div_le_div_of_nonneg_right h₁
    (by positivity : (0:ℚ) ≤ 2^n)).trans_lt (hd.trans_le (min_le_left _ _)))
  have e : issueJoint a b l u n = some (makeJoint (bisect b l n) (bisect a u n)
      (rateBisect (bisect b l n).2 (bisect a u n).1 n)) := by
    unfold issueJoint
    exact if_pos ⟨h.nonnegative,h.ordered,h.readings,h.sonic,hsep⟩
  exact ⟨_,e,issue_spec e,precision_of_widths (issue_widths h e) (hd.trans_le (min_le_right _ _))⟩

theorem solve_iff (a b l u ε : ℚ) :
    (∃ c, solveJoint a b l u ε = some c) ↔ 0 < ε ∧ Spread a b l u := by
  constructor
  · rintro ⟨c,h⟩
    unfold solveJoint at h
    split_ifs at h with hε
    exact ⟨hε,spread_of_issue h⟩
  rintro ⟨hε,h⟩
  obtain ⟨c,e,_⟩ := finite_joint h hε le_rfl
  exact ⟨c,by rw [solveJoint,if_pos hε,e]⟩

theorem solve_joint (h : solveJoint a b l u ε = some c) :
    JointGuarantee (candidates a b l u) (recover b l) (recover a u) c ∧ Precision c ε := by
  obtain ⟨hε,hv⟩ := (solve_iff a b l u ε).mp ⟨c,h⟩
  obtain ⟨c',e,w⟩ := finite_joint hv hε le_rfl
  rw [solveJoint,if_pos hε,e] at h
  exact Option.some.inj h ▸ w

end

/-! ## A feasible coefficient and reading for the estimate -/
/-- Choose the smallest admissible coefficient at the reported estimate.
The corresponding reading is rational even if both true limits are irrational. -/
def witnessK (a l x : ℚ) := max a ((l-trial 0 x)/trialHeat x)

section
variable {a b l u x ε : ℚ} {n : ℕ} {c : JointCertificate}

theorem witness_spec (hab : a ≤ b) (hlu : l ≤ u) (h : (x:ℝ) ∈ candidates a b l u) :
    1 < x ∧ witnessK a l x ∈ Icc a b ∧
    trial (witnessK a l x) x = max (trial a x) l ∧ trial (witnessK a l x) x ∈ Icc l u := by
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hlu' : (l:ℝ) ≤ u := by exact_mod_cast hlu
  obtain ⟨hx,hb,ha⟩ := (candidates_iff hab' hlu').mp h
  rw [← trial_cast] at hb ha
  have hy : l ≤ trial b x := by exact_mod_cast hb
  have hz : trial a x ≤ u := by exact_mod_cast ha
  have hh : 0 < trialHeat x := by
    have hh' := heat_pos hx
    rw [← heat_cast] at hh'
    exact_mod_cast hh'
  have he : trial (witnessK a l x) x = max (trial a x) l := by
    rcases le_total a ((l-trial 0 x)/trialHeat x) with e|e
    · have ef := (le_div_iff₀ hh).mp e
      have h₁ : trial a x ≤ l := by unfold trial at ef ⊢; linarith only [ef]
      rw [witnessK,max_eq_right e,max_eq_right h₁]
      unfold trial
      rw [div_mul_cancel₀ _ hh.ne']
      ring
    · have ef := (div_le_iff₀ hh).mp e
      have h₁ : l ≤ trial a x := by unfold trial at ef ⊢; linarith only [ef]
      rw [witnessK,max_eq_left e,max_eq_left h₁]
  refine ⟨by exact_mod_cast hx,⟨le_max_left _ _,max_le hab ?_⟩,he,?_⟩
  · rw [div_le_iff₀ hh]
    unfold trial at hy ⊢
    linarith only [hy]
  · rw [he]
    exact ⟨le_max_right _ _,max_le hz hlu⟩

theorem issue_witness (e : issueJoint a b l u n = some c) :
    let k := witnessK a l c.estimate
    let d := trial k c.estimate
    1 < c.estimate ∧ k ∈ Icc a b ∧ d = max (trial a c.estimate) l ∧ d ∈ Icc l u ∧
      response k c.estimate = d ∧ recover k d = c.estimate := by
  have hv := spread_of_issue e
  obtain ⟨hx,hk,he,hd⟩ := witness_spec hv.ordered hv.readings (issue_spec e).fit.1
  refine ⟨hx,hk,he,hd,(trial_cast _ _).symm,?_⟩
  let k := witnessK a l c.estimate
  have hk' : (0:ℝ) ≤ k := by exact_mod_cast hv.nonnegative.trans hk.1
  have ha : (1:ℝ) < c.estimate := by exact_mod_cast hx
  rw [trial_cast]
  obtain ⟨hl,hf⟩ := recover_spec hk' (response_gt hk' ha)
  exact (strict hk').injOn hl.le ha.le hf

theorem close_brackets {p : ℚ × ℚ} {X Y : ℝ} (hx : Brackets X p) (hy : Brackets Y p)
    (he : p.2 - p.1 < ε) : |X-Y| < (ε:ℝ) := by
  have ht : (p.2:ℝ)-p.1 < ε := by exact_mod_cast he
  exact abs_sub_lt_iff.mpr ⟨(sub_le_sub hx.high hy.low).trans_lt ht,
    (sub_le_sub hy.high hx.low).trans_lt ht⟩

theorem close_heat {p : ℚ × ℚ} {X Y : ℝ} (hx : Brackets X p) (hy : Brackets Y p)
    (he : trialHeat p.2 - trialHeat p.1 < ε) : |heat X-heat Y| < (ε:ℝ) := by
  have ht : ((heatBand p).2:ℝ)-(heatBand p).1 < ε := by
    simp only [heatBand]
    exact_mod_cast he
  have a := heat_in hx
  have b := heat_in hy
  exact abs_sub_lt_iff.mpr ⟨(sub_le_sub a.2 b.1).trans_lt ht,
    (sub_le_sub b.2 a.1).trans_lt ht⟩

theorem precision_spec {S : Set ℝ} {L H X r : ℝ} (h : JointGuarantee S L H c)
    (hc : Precision c ε) (hr : IsLeast (allowed S L H) r) (hx : Fits S L H X r) :
    r ≤ (c.rate.2:ℝ) ∧ (c.rate.2:ℝ) < r+ε ∧ Fits S L H c.estimate (r+ε) ∧
      |X-c.estimate| < (ε:ℝ) ∧ |heat X-heat c.estimate| < (ε:ℝ) := by
  have hw : (c.rate.2:ℝ) - c.rate.1 < ε := by exact_mod_cast hc.rate
  have he : (c.rate.2:ℝ) < r+ε := by linarith only [h.necessary _ _ hx,hw]
  obtain ⟨t,ht,_,hb,hu⟩ := h.optimal
  have e := ht.unique hr
  subst t
  rw [← (hu X).mp hx] at hb
  refine ⟨hr.2 ⟨_,h.fit⟩,he,⟨h.fit.1,?_,?_⟩,
    close_brackets hb h.estimate_inside hc.mach,close_heat hb h.estimate_inside hc.heat⟩
  · exact fun y hy => (h.fit.2.1 y hy).trans
      (mul_le_mul_of_nonneg_right he.le (sub_nonneg.mpr h.extent.order.le))
  · exact fun y hy => (h.fit.2.2 y hy).trans
      (mul_le_mul_of_nonneg_right he.le (sub_nonneg.mpr (positive_width h.extent).le))

end

/-! ## Loss of information near the sonic endpoint -/
noncomputable def reducedHeat (x : ℝ) := 2*(x+1)^3/(9*x*(x^2+2))

theorem heat_cube (x : ℝ) : heat x = (x-1)^3 * reducedHeat x := by
  unfold heat reducedHeat
  rw [← mul_div_assoc]
  ring

theorem reduced_lower {x : ℝ} (h : 1 ≤ x) : (3-(x-1))*reducedHeat x ≤ weight x := by
  have hx : 0 < x := zero_lt_one.trans_le h
  have he : weight x - (3-(x-1))*reducedHeat x =
      2*(x+1)^2*(x-1)*(x^4+x^3-x^2+6*x-2) / (9*x^2*(x^2+2)^2) := by
    unfold weight reducedHeat
    field_simp
    ring
  have hv : 0 ≤ x^4+x^3-x^2+6*x-2 := by
    linarith only [pow_le_pow_right₀ h (by decide : 2 ≤ 3),h,
      pow_nonneg hx.le 4]
  have hh := sub_nonneg.mpr h
  rw [← sub_nonneg,he]
  positivity

/-- A terminal subinterval close to the sonic threshold loses almost
three times its relative Mach width in relative heat width. -/
theorem sonic_loss {L H η : ℝ} (hl : 1 ≤ L) (ho : L < H)
    (hu : H ≤ 1+η) (hs : H-L ≤ η*(H-1)) (he : η ≤ 1) :
    (3-7*η)*(H-L) * heat H ≤ (heat H-heat L)*(H-1) := by
  have h₁ := hl.trans_lt ho
  have h₂ := sub_pos.mpr h₁
  have h₄ : 0 < reducedHeat H := by
    have hH : 0 < H := zero_lt_one.trans h₁
    unfold reducedHeat
    positivity
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope heat heatSlope ho
    (fun _ hz => (heat_derivative (hl.trans hz.1)).continuousAt.continuousWithinAt)
    (fun _ hz => heat_derivative (hl.trans hz.1.le))
  have hw : (3-η)*reducedHeat H ≤ weight t := by
    have hm := weight_decreasing (hl.trans ht.1.le) h₁.le ht.2
    exact (mul_le_mul_of_nonneg_right (by linarith only [hu] :
      3-η ≤ 3-(H-1)) h₄.le).trans ((reduced_lower h₁.le).trans hm.le)
  have hb : (1-η)*(H-1) ≤ t-1 := by linarith only [hs,ht.1]
  have hc : (3-7*η)*(H-1)^2*reducedHeat H ≤ heatSlope t := by
    have hh : 3-7*η ≤ (1-η)^2*(3-η) := by
      linarith only [mul_nonneg (sq_nonneg η) (show 0 ≤ 5-η by linarith only [he])]
    have hu' : 0 ≤ 1-η := sub_nonneg.mpr he
    rw [slope_factor]
    refine le_trans ?_ (mul_le_mul
      (pow_le_pow_left₀ (mul_nonneg hu' h₂.le) hb 2) hw
      (mul_nonneg (by linarith only [he]) h₄.le) (sq_nonneg _))
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg (H-1)) h₄.le)]
  rw [← (eq_div_iff (sub_pos.mpr ho).ne').mp eq,heat_cube H]
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg (sub_nonneg.mpr ho.le) h₂.le)]

theorem loss_floor {q : ℚ × ℚ} {η : ℝ} (hl : (1:ℝ) ≤ q.1) (ho : (q.1:ℝ) < q.2)
    (hu : (q.2:ℝ) ≤ 1+η) (hs : (q.2:ℝ)-q.1 ≤ η*((q.2:ℝ)-1)) (he : η ≤ 1) :
    (3-7*η)*((q.2:ℝ)-q.1) ≤ (1-(retainedFraction (1,1) q:ℝ))*((q.2:ℝ)-1) := by
  have hp := heat_pos (hl.trans_lt ho)
  have hs' := sonic_loss hl ho hu hs he
  have hα := (retained_cast (1,1) q).le.trans (min_le_right _ _)
  simp only [Rat.cast_one,heat_one,sub_zero] at hα
  have hv := (le_div_iff₀ hp).mp hα
  apply le_of_mul_le_mul_right _ hp
  linarith only [hs',mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr (hl.trans ho.le))]

/-! ## Optimality of the factor three -/
theorem bisect_sonic (k : ℚ) (n : ℕ) : bisect k (1/2) n = (1,1) := by
  induction n with
  | zero => norm_num [bisect,span]
  | succ n ih => rw [bisect,ih]; norm_num [halve,center,trial,trialHeat]

/-- Sharpness on actual rational data, with arbitrary fixed coefficient
and arbitrarily small uncertainty. Every sufficiently fine dyadic
enclosure for the chosen data violates a proposed smaller coefficient. -/
theorem loss_sharp {c ε : ℝ} (hc : c < 3) (he : 0 < ε) {k : ℚ} (hk : 0 ≤ k) :
    ∃ u : ℚ, 1/2 < u ∧ (u:ℝ) < 1/2+ε ∧
      ∃ N, ∀ n ≥ N,
        let p := bisect k (1/2) n
        let q := bisect k u n
        p.2 < q.1 ∧ (q.2:ℝ) < 1+ε ∧
        c*(((p.2:ℝ)-p.1)+((q.2:ℝ)-q.1)) <
          (1-(retainedFraction p q:ℝ))*((q.2:ℝ)-p.1) := by
  let η := min (1/2) ((3-c)/8)
  have hη : 0 < η := lt_min (by norm_num) (by linarith only [hc])
  have hη' : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hη'' : c < 3-7*η := by linarith only [hc,show η ≤ (3-c)/8 from min_le_right _ _]
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn (show (0:ℝ) < min (η/2) (ε/2) from
    lt_min (by positivity) (by positivity))
  let u : ℚ := 1/2 + t
  have ht₀ : 0 < t := by exact_mod_cast ht
  have hu : 1/2 < u := lt_add_of_pos_right _ ht₀
  have hu' : (u:ℝ) = 1/2+(t:ℝ) := by simp [u]
  have h1 : (1:ℝ)/2 < u := by linarith only [hu',ht]
  have hk' : (0:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hv,hv'⟩ := recover_spec hk' h1
  have h₀ := (secant hk' (le_refl (1:ℝ)) le_rfl hv.le le_rfl).1
  rw [response_one,hv'] at h₀
  have hd : 0 < η*(recover k u - 1) := mul_pos hη (sub_pos.mpr hv)
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ((u:ℝ)/(η*(recover k u-1)))
    (by norm_num : (1:ℝ) < 2)
  have hta := ht'.trans_le (min_le_left _ _)
  have htb := ht'.trans_le (min_le_right _ _)
  refine ⟨u,hu,by linarith only [hu',htb,he],N,fun n hn => ?_⟩
  let q := bisect k u n
  have hq := bisect_spec hk u n
  have hw : (q.2:ℝ)-q.1 = (u:ℝ)/2^n := by
    have e := bisect_width k u n
    rw [span,if_pos hu] at e
    exact_mod_cast e
  have hd' := (div_lt_iff₀ hd).mp (hN.trans_le (pow_le_pow_right₀ (by norm_num) hn))
  have hδ : (q.2:ℝ)-q.1 < η*(recover k u - 1) := by
    rw [hw,div_lt_iff₀ (by positivity),mul_comm]
    exact hd'
  have hδ' := hδ.trans_le (mul_le_of_le_one_left (sub_nonneg.mpr hv.le) hη')
  have hu₀ : 0 < (u:ℝ) := by linarith only [h1]
  have hw₀ : 0 < (q.2:ℝ)-q.1 := by rw [hw]; positivity
  have hl : (1:ℝ) < q.1 := by
    have hh : recover k u ≤ (q.2:ℝ) := hq.high
    linarith only [hδ',hh]
  have hz : (q.2:ℝ) < 1+η ∧ (q.2:ℝ) < 1+ε := by
    have hh : (q.1:ℝ) ≤ recover k u := hq.low
    constructor <;> linarith only [hδ',hh,hu',h₀,hta,htb,hη,he]
  have hr : (q.2:ℝ)-q.1 ≤ η*((q.2:ℝ)-1) :=
    hδ.le.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hq.high _) hη.le)
  have hx := loss_floor hl.le (sub_pos.mp hw₀) hz.1.le hr hη'
  simp only [bisect_sonic,Rat.cast_one,sub_self,zero_add]
  exact ⟨by exact_mod_cast hl,hz.2,(mul_lt_mul_of_pos_right hη'' hw₀).trans_le hx⟩

end Kasumi.Drive
#print axioms Kasumi.Drive.chord_heat
#print axioms Kasumi.Drive.heat_increment_mono
#print axioms Kasumi.Drive.heat_increment
#print axioms Kasumi.Drive.fit_above
#print axioms Kasumi.Drive.inner_extent
#print axioms Kasumi.Drive.outer_distances
#print axioms Kasumi.Drive.feasible_estimate
#print axioms Kasumi.Drive.necessary_rate
#print axioms Kasumi.Drive.point_mono
#print axioms Kasumi.Drive.point_cast
#print axioms Kasumi.Drive.crossing_cast
#print axioms Kasumi.Drive.rate_step
#print axioms Kasumi.Drive.rate_bisect_spec
#print axioms Kasumi.Drive.rate_width
#print axioms Kasumi.Drive.retained_cast
#print axioms Kasumi.Drive.retained_spec
#print axioms Kasumi.Drive.make_joint_spec
#print axioms Kasumi.Drive.issue_spec
#print axioms Kasumi.Drive.slope_cap_pos
#print axioms Kasumi.Drive.recover_upper
#print axioms Kasumi.Drive.near_spec
#print axioms Kasumi.Drive.gap_spec
#print axioms Kasumi.Drive.spread_iff
#print axioms Kasumi.Drive.heat_fraction
#print axioms Kasumi.Drive.retained_cubic
#print axioms Kasumi.Drive.loss_bound
#print axioms Kasumi.Drive.rate_span
#print axioms Kasumi.Drive.point_spread
#print axioms Kasumi.Drive.unscaled_widths
#print axioms Kasumi.Drive.bisect_top
#print axioms Kasumi.Drive.spans_nonneg
#print axioms Kasumi.Drive.total_width
#print axioms Kasumi.Drive.separated
#print axioms Kasumi.Drive.budget_rate
#print axioms Kasumi.Drive.budget_mach
#print axioms Kasumi.Drive.issue_widths
#print axioms Kasumi.Drive.enough_steps
#print axioms Kasumi.Drive.precision_of_widths
#print axioms Kasumi.Drive.spread_of_issue
#print axioms Kasumi.Drive.finite_joint
#print axioms Kasumi.Drive.solve_iff
#print axioms Kasumi.Drive.solve_joint
#print axioms Kasumi.Drive.witness_spec
#print axioms Kasumi.Drive.issue_witness
#print axioms Kasumi.Drive.close_brackets
#print axioms Kasumi.Drive.close_heat
#print axioms Kasumi.Drive.precision_spec
#print axioms Kasumi.Drive.heat_cube
#print axioms Kasumi.Drive.reduced_lower
#print axioms Kasumi.Drive.sonic_loss
#print axioms Kasumi.Drive.loss_floor
#print axioms Kasumi.Drive.bisect_sonic
#print axioms Kasumi.Drive.loss_sharp
