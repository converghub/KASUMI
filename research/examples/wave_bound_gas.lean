import wave_bound_algebra

/-! Explicit secants for the compressive gas branch. These formulas avoid estimates
containing either inverse shock strength above one or a derivative supremum. -/

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

namespace Gas

variable {R : ℚ}

def densityCap : Budget := ⟨3,4/3⟩

def pressureMax (R : ℚ) : ℚ := (4*R^2-1)/6

def pressureCap (R : ℚ) : Budget := ⟨pressureMax R,4*R/3⟩

def energyCap (R : ℚ) : Budget := ⟨pressureMax R,(4*R+2)/9⟩

def entropyCap (R : ℚ) : Budget := ⟨pressureMax R,4*R/27⟩

theorem ratio_diff (q w : Shock.Strength) :
    |q.R - w.R| ≤ 4/3 * |q.Q-w.Q| := by
  have hx := q.supersonic
  have hy := w.supersonic
  have h₁ : 3 ≤ q.Q^2+2 := by nlinarith
  have h₂ : 3 ≤ w.Q^2+2 := by nlinarith
  have ht : 6*(q.Q+w.Q)/((q.Q^2+2)*(w.Q^2+2)) ≤ 4/3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),
      sq_nonneg (q.Q-1),sq_nonneg (w.Q-1),hx,hy]
  have he : q.R - w.R = 6*(q.Q+w.Q)/((q.Q^2+2)*(w.Q^2+2)) * (q.Q-w.Q) := by
    unfold Shock.Strength.R
    field_simp
    ring
  rw [he,abs_mul,abs_of_nonneg (by have := q.Q_pos; have := w.Q_pos; positivity)]
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

theorem densityScale (c : Bool) :
    Good R (fun x => Shock.densityScale (wave x) c) densityCap := by
  refine ⟨by norm_num [densityCap],by norm_num [densityCap],?_,?_⟩
  · intro x _
    cases c
    · norm_num [densityCap,Shock.densityScale]
    · simpa [densityCap,Shock.densityScale,Real.norm_of_nonneg (wave x).R_pos.le] using
        (wave x).R_lt.le
  · intro x hx y hy
    cases c
    · change ‖(1:ℝ) - 1‖ ≤ _
      rw [sub_self,norm_zero]
      exact mul_nonneg (by norm_num [densityCap]) (abs_nonneg _)
    · simpa [densityCap,Shock.densityScale,Real.norm_eq_abs,wave_Q hx.1,wave_Q hy.1] using
        ratio_diff (wave x) (wave y)

theorem speed_identity (q : Shock.Strength) : q.Q / q.R = (q.Q + 2*q.Q⁻¹)/3 := by
  have hq := q.Q_pos.ne'
  unfold Shock.Strength.R
  field_simp
  ring

theorem velocityScale (hR : 1 ≤ (R : ℝ)) (c : Bool) :
    Good R (fun x => Shock.velocityScale (wave x) c) (waveCap R) := by
  cases c
  · exact strength hR
  have hs := strength hR
  have hi := hs.reciprocal (fun x _ => (wave x).supersonic.le)
  have two : Good R (fun _ => (2 : ℝ)) (fixed 2) := Good.number (by norm_num)
  have third : Good R (fun _ => (1/3 : ℝ)) (fixed (1/3)) := Good.number (by rw [abs_of_pos (by norm_num)]; norm_num)
  refine ((hs.add (two.mul hi)).mul third).weaken ?_ ?_ |>.congr ?_
  · norm_num [plus,times,fixed,waveCap]
    linarith
  · norm_num [plus,times,fixed,waveCap]
  · intro x _
    change _ = (wave x).Q / (wave x).R
    rw [speed_identity]
    ring

theorem max_half (hR : 1 ≤ (R : ℝ)) : (1:ℝ)/2 ≤ pressureMax R := by
  norm_num [pressureMax]
  nlinarith

theorem pressure_high (q : Shock.Strength) (hx : q.Q ≤ R) :
    q.R * q.down ≤ (pressureMax R : ℝ) := by
  rw [pressure_of_strength]
  norm_num [pressure,pressureMax]
  nlinarith [q.Q_pos]

theorem down_high (q : Shock.Strength) (hx : q.Q ≤ R) :
    q.down ≤ (pressureMax R : ℝ) :=
  (le_mul_of_one_le_left q.down_pos.le q.compressive.le).trans (pressure_high q hx)

theorem up_low (hR : 1 ≤ (R : ℝ)) (k : ℚ) (hk : 0 ≤ k) :
    Good R (fun x => (wave x).up) ⟨pressureMax R,k⟩ := by
  have h : Good R (fun _ => (1/2 : ℝ)) (fixed (1/2)) := Good.number (by rw [abs_of_pos (by norm_num)]; norm_num)
  refine (h.weaken (v := ⟨pressureMax R,k⟩) ?_ ?_).congr fun x _ => (wave x).up_eq.symm
  · simpa [fixed] using max_half hR
  · simpa [fixed] using hk

theorem pressureScale (hR : 1 ≤ (R : ℝ)) (c : Bool) :
    Good R (fun x => Shock.densityScale (wave x) c * Shock.energyScale (wave x) c)
      (pressureCap R) := by
  have hr := zero_le_one.trans hR
  have hr' := Rat.cast_nonneg.mp hr
  cases c
  · exact (up_low hR (4*R/3) (by positivity)).congr (fun x _ => (one_mul _).symm)
  refine ⟨(by simpa [pressureCap] using (by norm_num : (0 : ℝ) ≤ 1/2).trans (max_half hR)),
    by simp only [pressureCap]; positivity,?_,?_⟩
  · intro x hx
    change ‖(wave x).R * (wave x).down‖ ≤ (pressureMax R : ℝ)
    rw [Real.norm_of_nonneg (mul_pos (wave x).R_pos (wave x).down_pos).le]
    exact pressure_high _ ((wave_Q hx.1).trans_le hx.2)
  · intro x hx y hy
    change ‖(wave x).R*(wave x).down - (wave y).R*(wave y).down‖ ≤ _
    rw [pressure_of_strength,pressure_of_strength,wave_Q hx.1,wave_Q hy.1,
      Real.norm_eq_abs,show pressure x - pressure y = (4/6)*(x^2-y^2) by unfold pressure; ring,
      abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4/6)]
    have hb := (Good.idStrength hR).sq.rate x hx y hy
    rw [Real.norm_eq_abs] at hb
    exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4/6)).trans_eq
      (by simp [pressureCap,square,times]; ring)

end Gas

end Kasumi.Drive.Bound

/-! Secants for caloric energy and the gas entropy coordinate p/ρ².
Factoring the latter reveals cancellation of the leading inverse powers near one. -/

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

namespace Gas

variable {R : ℚ}

theorem down_identity (q : Shock.Strength) :
    q.down = (4*q.Q^2 + 7 - 2*(q.Q⁻¹)^2)/18 := by
  have hq := q.Q_pos.ne'
  unfold Shock.Strength.down Shock.Strength.R
  field_simp
  ring

theorem down_diff (hR : 1 ≤ (R : ℝ)) {x y : ℝ}
    (hx : x ∈ strengths R) (hy : y ∈ strengths R) :
    ‖(wave x).down - (wave y).down‖ ≤ ((energyCap R).slope : ℝ) * |x-y| := by
  have hi := (Good.idStrength hR).reciprocal (fun _ hx => hx.1.le)
  have h₁ := (Good.idStrength hR).sq.rate x hx y hy
  have h₂ := hi.sq.rate x hx y hy
  rw [down_identity,down_identity,wave_Q hx.1,wave_Q hy.1]
  rw [Real.norm_eq_abs] at h₁ h₂ ⊢
  have he : (4*x^2+7-2*(x⁻¹)^2)/18 - (4*y^2+7-2*(y⁻¹)^2)/18 =
      (4*(x^2-y^2) - 2*((x⁻¹)^2-(y⁻¹)^2))/18 := by ring
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 18)]
  refine (div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num : (0:ℝ) ≤ 18)).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4))
      (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)))
    (by norm_num : (0:ℝ) ≤ 18)).trans_eq (by simp [energyCap,square,times]; ring)

theorem energyScale (hR : 1 ≤ (R : ℝ)) (c : Bool) :
    Good R (fun x => Shock.energyScale (wave x) c) (energyCap R) := by
  have hr := zero_le_one.trans hR
  have hr' := Rat.cast_nonneg.mp hr
  cases c
  · exact up_low hR ((4*R+2)/9) (by positivity)
  refine ⟨(by simpa [energyCap] using (by norm_num : (0 : ℝ) ≤ 1/2).trans (max_half hR)),
    by simp only [energyCap]; positivity,?_,fun _ hx _ hy => down_diff hR hx hy⟩
  intro x hx
  change ‖(wave x).down‖ ≤ _
  rw [Real.norm_of_nonneg (wave x).down_pos.le]
  exact down_high _ ((wave_Q hx.1).trans_le hx.2)

theorem entropy_identity (q : Shock.Strength) :
    q.down / q.R = (4*q.Q^2 + 15 + 12/q.Q^2 - 4/q.Q^4)/54 := by
  have hq := q.Q_pos.ne'
  rw [down_identity]
  unfold Shock.Strength.R
  field_simp
  ring

theorem secant_factor {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    |1-u*v*(3-u-v)| ≤ 1 := by
  have he : 1-u*v*(3-u-v) =
      (1-u)^2*v + (1-v)^2*u + (1-u)*(1-v) := by ring
  have hp : 0 ≤ 1-u*v*(3-u-v) := by
    rw [he]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hv'))
  rw [abs_of_nonneg hp]
  exact sub_le_self _ (mul_nonneg (mul_nonneg hu hv) (by linarith))

theorem entropy_diff (q w : Shock.Strength) :
    |q.down/q.R - w.down/w.R| ≤ (4/54)*|q.Q^2-w.Q^2| := by
  have hq := q.Q_pos.ne'
  have hw := w.Q_pos.ne'
  have h : |1-(q.Q^2)⁻¹*(w.Q^2)⁻¹*(3-(q.Q^2)⁻¹-(w.Q^2)⁻¹)| ≤ 1 := by
    refine secant_factor (by positivity) ?_ (by positivity) ?_
    · exact inv_le_one_of_one_le₀ (by nlinarith [q.supersonic])
    · exact inv_le_one_of_one_le₀ (by nlinarith [w.supersonic])
  have he : q.down/q.R - w.down/w.R =
      (4/54)*(q.Q^2-w.Q^2)*(1-(q.Q^2)⁻¹*(w.Q^2)⁻¹*(3-(q.Q^2)⁻¹-(w.Q^2)⁻¹)) := by
    rw [entropy_identity,entropy_identity]
    field_simp
    ring
  rw [he,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4/54)]
  exact mul_le_of_le_one_right (by positivity) h

theorem entropyScale (hR : 1 ≤ (R : ℝ)) (c : Bool) :
    Good R (fun x => Shock.energyScale (wave x) c / Shock.densityScale (wave x) c)
      (entropyCap R) := by
  have hr := zero_le_one.trans hR
  have hr' := Rat.cast_nonneg.mp hr
  cases c
  · exact (up_low hR (4*R/27) (by positivity)).congr (fun x _ => (div_one _).symm)
  refine ⟨(by simpa [entropyCap] using (by norm_num : (0 : ℝ) ≤ 1/2).trans (max_half hR)),
    by simp only [entropyCap]; positivity,?_,?_⟩
  · intro x hx
    change ‖(wave x).down/(wave x).R‖ ≤ _
    rw [Real.norm_of_nonneg (div_pos (wave x).down_pos (wave x).R_pos).le]
    exact (div_le_self (wave x).down_pos.le (wave x).compressive.le).trans
      (down_high _ ((wave_Q hx.1).trans_le hx.2))
  · intro x hx y hy
    rw [Real.norm_eq_abs]
    refine (entropy_diff (wave x) (wave y)).trans ?_
    rw [wave_Q hx.1,wave_Q hy.1]
    have hb := (Good.idStrength hR).sq.rate x hx y hy
    rw [Real.norm_eq_abs] at hb
    exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4/54)).trans_eq
      (by simp [entropyCap,square,times]; ring)

end Gas

end Kasumi.Drive.Bound

/-! Gas components on either extension. Rewriting the inverse profile as an exponential
of the opposite phase avoids squaring a reciprocal Lipschitz loss. -/

namespace Kasumi.Drive.Bound
open Coupled General Set Budget

namespace Gas

variable {R A E : ℚ} {M Y Z b a : ℝ} {p : X}

def profileCap (A E : ℚ) : Budget := ⟨E,E*A⟩

def entries (R A E : ℚ) : Nine where
  density := densityCap.times (profileCap A E).square
  velocity := (frameCap R).plus ((waveCap R).times (profileCap A E))
  energy := (energyCap R).times (profileCap A E).square
  pressure := pressureCap R
  flux := fixed 0
  deformation := fixed 0
  stored := fixed 0
  viscosity := fixed 0
  stress := pressureCap R

def entropy (R A E : ℚ) : Budget :=
  (entropyCap R).times (profileCap A E).square.square

theorem phase (h : Point R A E M Y Z b a p) :
    Good R (fun x => (-Z / (wave x).Q)*p 2 + (Y / (wave x).Q)*p 3) ⟨A,A⟩ := by
  have hi := (strength h.wide).reciprocal (fun x _ => (wave x).supersonic.le)
  have hf := (Good.number h.phase).mul hi
  refine (hf.weaken (v := ⟨A,A⟩) (by simp [times,fixed]) (by simp [times,fixed,waveCap])).congr ?_
  intro x _
  simp only [div_eq_mul_inv]
  ring

theorem profile (h : Point R A E M Y Z b a p) :
    Good R (fun x => (Shock.profile (wave x) Y Z).a p) (profileCap A E) :=
  (phase h).exponential h.exposure

theorem inverse (h : Point R A E M Y Z b a p) :
    Good R (fun x => ((Shock.profile (wave x) Y Z).a p)⁻¹) (profileCap A E) :=
  ((phase h).neg.exponential h.exposure).congr fun _ _ => Real.exp_neg _

theorem material (h : Point R A E M Y Z b a p) (c : Bool) :
    Material R p (fun x => (Shock.sample (wave x) M Y Z).field c ()) (entries R A E) := by
  have hf := profile h
  have hp := pressureScale h.wide c
  refine ⟨?_,?_,(energyScale h.wide c).mul hf.sq,hp,fun _ => zeroCap,fun _ _ => zeroCap,
    zeroCap,fun _ _ => zeroCap,?_⟩
  · refine ((densityScale c).mul (inverse h).sq).congr ?_
    intro x _
    rw [inv_pow]
    exact (div_eq_mul_inv _ _).symm
  · exact fun j => (h.frame.add ((velocityScale h.wide c).mul hf)).whenTrue (j = 0)
  · intro i j
    exact (hp.neg.whenTrue (i = j)).congr (fun _ _ => (Shock.stress _ _ _ _ _ p i j).symm)

theorem entropy_good (h : Point R A E M Y Z b a p) (c : Bool) :
    Good R (fun x => (Shock.sample (wave x) M Y Z).entropy c () p) (entropy R A E) := by
  refine ((entropyScale h.wide c).mul (profile h).sq.sq).congr ?_
  intro x _
  rw [← pow_mul]
  rfl

end Gas

end Kasumi.Drive.Bound

#print axioms Kasumi.Drive.Bound.Gas.ratio_diff
#print axioms Kasumi.Drive.Bound.Gas.densityScale
#print axioms Kasumi.Drive.Bound.Gas.speed_identity
#print axioms Kasumi.Drive.Bound.Gas.velocityScale
#print axioms Kasumi.Drive.Bound.Gas.max_half
#print axioms Kasumi.Drive.Bound.Gas.pressure_high
#print axioms Kasumi.Drive.Bound.Gas.down_high
#print axioms Kasumi.Drive.Bound.Gas.up_low
#print axioms Kasumi.Drive.Bound.Gas.pressureScale
#print axioms Kasumi.Drive.Bound.Gas.down_identity
#print axioms Kasumi.Drive.Bound.Gas.down_diff
#print axioms Kasumi.Drive.Bound.Gas.energyScale
#print axioms Kasumi.Drive.Bound.Gas.entropy_identity
#print axioms Kasumi.Drive.Bound.Gas.secant_factor
#print axioms Kasumi.Drive.Bound.Gas.entropy_diff
#print axioms Kasumi.Drive.Bound.Gas.entropyScale
#print axioms Kasumi.Drive.Bound.Gas.phase
#print axioms Kasumi.Drive.Bound.Gas.profile
#print axioms Kasumi.Drive.Bound.Gas.inverse
#print axioms Kasumi.Drive.Bound.Gas.material
#print axioms Kasumi.Drive.Bound.Gas.entropy_good
