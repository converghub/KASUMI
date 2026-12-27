import Jump

/-!
Entropy production of a perfect-gas shock. A quadratic error on all
subintervals disappears under bisection. Applying that principle to
the tangents of the logarithm yields two-sided cubic bounds without
any asymptotic expansion.
-/
noncomputable section
namespace Kasumi.ShockEntropy
open Kasumi.Jump Real

def A (γ t : ℝ) := (γ+1)*t+(γ-1)
def B (γ t : ℝ) := (γ-1)*t+(γ+1)
def coeff (γ t : ℝ) := (γ^2-1)/(t*A γ t*B γ t)
def cube (t : ℝ) := (t-1)^3/3

theorem bisect {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C) (f : ℝ → ℝ)
    (local_bound : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      f x - f y ≤ C * (y-x)^2) :
    f a ≤ f b := by
  have amp (n : ℕ) (x y : ℝ) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      ((n:ℝ)+1)*(f x - f y) ≤ C * (y-x)^2 := by
    induction n generalizing x y with
    | zero => simpa only [Nat.cast_zero,zero_add,one_mul] using local_bound x y hx hxy hy
    | succ n ih =>
      rw [Nat.cast_succ]
      by_cases h : f x ≤ f y
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))
          (mul_nonneg hC (sq_nonneg _))
      have h' := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr (le_of_not_ge h))
      have l : x ≤ (x+y)/2 := by linarith only [hxy]
      have r : (x+y)/2 ≤ y := by linarith only [hxy]
      linarith only [h',ih x _ hx l (r.trans hy),ih _ y (hx.trans l) r hy]
  by_contra! h
  have hf := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (C*(b-a)^2/(f a - f b))
  linarith only [(div_lt_iff₀ hf).mp hn,hf,amp n a b le_rfl hab le_rfl]

theorem logs {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 - x/y ≤ log y - log x ∧ log y - log x ≤ y/x - 1 := by
  rw [← log_div hy.ne' hx.ne']
  have h := div_pos hy hx
  exact ⟨by simpa only [inv_div] using one_sub_inv_le_log_of_pos h,log_le_sub_one_of_pos h⟩

variable {γ x y : ℝ}

theorem factors (hg : 1 < γ) (hx : 1 ≤ x) :
    0 < x ∧ 0 < A γ x ∧ 0 < B γ x := by
  have hp : 0 < x := by linarith only [hx]
  have h : 0 < γ := by linarith only [hg]
  have h' := sub_pos.mpr hg
  unfold A B
  exact ⟨hp,by positivity,by positivity⟩

theorem coeff_pos (hg : 1 < γ) (hx : 1 ≤ x) : 0 < coeff γ x := by
  obtain ⟨hp,ha,hb⟩ := factors hg hx
  exact div_pos (by nlinarith only [hg]) (by positivity)

theorem coeff_anti (hg : 1 < γ) (hx : 1 ≤ x) (hy : x ≤ y) :
    coeff γ y ≤ coeff γ x := by
  obtain ⟨hp,ha,hb⟩ := factors hg hx
  have am : A γ x ≤ A γ y := by unfold A; nlinarith only [hg,hy]
  have bm : B γ x ≤ B γ y := by unfold B; nlinarith only [hg,hy]
  exact div_le_div_of_nonneg_left (by nlinarith only [hg]) (by positivity)
    (mul_le_mul (mul_le_mul hy am ha.le (hp.le.trans hy)) bm hb.le
      (mul_nonneg (hp.le.trans hy) (ha.le.trans am)))

theorem log_ratio (hg : 1 < γ) (hx : 1 ≤ x) (hy : x ≤ y) :
    (4*γ*(y-x))/(A γ y * B γ y) ≤ log (ratio γ y) - log (ratio γ x) ∧
    log (ratio γ y) - log (ratio γ x) ≤ (4*γ*(y-x))/(A γ x * B γ x) := by
  obtain ⟨px,ax,bx⟩ := factors hg hx
  obtain ⟨py,ay,by'⟩ := factors hg (hx.trans hy)
  obtain ⟨l,r⟩ := logs (density_ratio_pos hg px) (density_ratio_pos hg py)
  have bm : B γ x ≤ B γ y := by unfold B; nlinarith only [hg,hy]
  have h : 0 ≤ 4*γ*(y-x) := mul_nonneg (by linarith only [hg]) (sub_nonneg.mpr hy)
  have cross : A γ y * B γ x - A γ x * B γ y = 4*γ*(y-x) := by
    unfold A B
    ring
  have e₁ : 1 - ratio γ x / ratio γ y = 4*γ*(y-x)/(A γ y * B γ x) := by
    change 1 - A γ x / B γ x / (A γ y / B γ y) = _
    rw [← cross]
    field_simp
    ring
  have e₂ : ratio γ y / ratio γ x - 1 = 4*γ*(y-x)/(A γ x * B γ y) := by
    change A γ y / B γ y / (A γ x / B γ x) - 1 = _
    rw [← cross]
    field_simp
    ring
  rw [e₁] at l
  rw [e₂] at r
  exact ⟨le_trans (div_le_div_of_nonneg_left h (by positivity)
    (mul_le_mul_of_nonneg_left bm ay.le)) l,r.trans (div_le_div_of_nonneg_left h
    (by positivity) (mul_le_mul_of_nonneg_left bm ax.le))⟩

theorem log_pressure (hx : 1 ≤ x) (hy : x ≤ y) :
    (y-x)/x - (y-x)^2 ≤ log y - log x ∧
    log y - log x ≤ (y-x)/y + (y-x)^2 := by
  have px : 0 < x := by linarith only [hx]
  have py := px.trans_le hy
  have h : (y-x)/x - (y-x)/y ≤ (y-x)^2 := by
    rw [show (y-x)/x - (y-x)/y = (y-x)^2/(x*y) by field_simp; ring]
    exact div_le_self (sq_nonneg _) (by nlinarith only [hx,hy])
  have hl := logs px py
  rw [show 1-x/y = (y-x)/y by field_simp,
      show y/x-1 = (y-x)/x by field_simp] at hl
  constructor <;> linarith only [hl.1,hl.2,h]

theorem coeff_identity (hg : 1 < γ) (hx : 1 ≤ x) (h : ℝ) :
    h/x - γ * (4*γ*h/(A γ x*B γ x)) = coeff γ x * ((x-1)^2*h) := by
  obtain ⟨px,ax,bx⟩ := factors hg hx
  unfold coeff
  field_simp
  unfold A B
  ring

theorem local_bounds (hg : 1 < γ) (hx : 1 ≤ x) (hy : x ≤ y) :
    coeff γ x * ((x-1)^2*(y-x)) - (y-x)^2 ≤ entropy γ y - entropy γ x ∧
    entropy γ y - entropy γ x ≤ coeff γ y * ((y-1)^2*(y-x)) + (y-x)^2 := by
  have hγ : 0 ≤ γ := by linarith only [hg]
  have r := log_ratio hg hx hy
  have s := log_pressure hx hy
  rw [← coeff_identity hg hx,← coeff_identity hg (hx.trans hy)]
  unfold entropy
  constructor
  · linarith only [s.1,mul_le_mul_of_nonneg_left r.2 hγ]
  · linarith only [s.2,mul_le_mul_of_nonneg_left r.1 hγ]

theorem cube_bounds (hy : x ≤ y) {b : ℝ} (hb : y ≤ b) :
    cube y - cube x ≤ (x-1)^2*(y-x) + b*(y-x)^2 ∧
    (y-1)^2*(y-x) ≤ cube y - cube x + b*(y-x)^2 := by
  unfold cube
  constructor
  · linarith only [mul_nonneg (show 0 ≤ 3*b - 2*x - y + 3 by linarith only [hb,hy])
      (sq_nonneg (y-x))]
  · linarith only [mul_nonneg (show 0 ≤ 3*b - x - 2*y + 3 by linarith only [hb,hy])
      (sq_nonneg (y-x))]

theorem cubic (hg : 1 < γ) (hx : 1 ≤ x) (hy : x ≤ y) :
    coeff γ y * (cube y - cube x) ≤ entropy γ y - entropy γ x ∧
    entropy γ y - entropy γ x ≤ coeff γ x * (cube y - cube x) := by
  have py : 0 < y := by linarith only [hx,hy]
  have cx := coeff_pos hg hx
  have cy := coeff_pos hg (hx.trans hy)
  constructor
  · have est : entropy γ x - coeff γ y * cube x ≤ entropy γ y - coeff γ y * cube y := by
      refine bisect (C:=1+coeff γ y*y) hy (by positivity)
        (fun t => entropy γ t - coeff γ y * cube t) ?_
      intro u v hu hv hw
      dsimp only
      have e := (local_bounds hg (hx.trans hu) hv).1
      have g := (cube_bounds hv hw).1
      have l := coeff_anti hg (hx.trans hu) (hv.trans hw)
      linarith only [e,mul_le_mul_of_nonneg_left g cy.le,
        mul_le_mul_of_nonneg_right l (mul_nonneg (sq_nonneg (u-1)) (sub_nonneg.mpr hv))]
    linarith only [est]
  · have est : coeff γ x * cube x - entropy γ x ≤ coeff γ x * cube y - entropy γ y := by
      refine bisect (C:=1+coeff γ x*y) hy (by positivity)
        (fun t => coeff γ x * cube t - entropy γ t) ?_
      intro u v hu hv hw
      dsimp only
      have e := (local_bounds hg (hx.trans hu) hv).2
      have g := (cube_bounds hv hw).2
      have l := coeff_anti hg hx (hu.trans hv)
      linarith only [e,mul_le_mul_of_nonneg_left g cx.le,
        mul_le_mul_of_nonneg_right l (mul_nonneg (sq_nonneg (v-1)) (sub_nonneg.mpr hv))]
    linarith only [est]

theorem strict {γ x y : ℝ} (hg : 1 < γ) (hx : 1 ≤ x) (hy : x < y) :
    entropy γ x < entropy γ y := by
  have h : cube x < cube y := by
    unfold cube
    exact div_lt_div_of_pos_right (pow_lt_pow_left₀ (sub_lt_sub_right hy 1)
      (sub_nonneg.mpr hx) (by decide : (3:ℕ) ≠ 0)) (by norm_num)
  exact sub_pos.mp ((mul_pos (coeff_pos hg (hx.trans hy.le)) (sub_pos.mpr h)).trans_le
    (cubic hg hx hy.le).1)

theorem one (hg : 1 < γ) : entropy γ 1 = 0 := by
  have h : ratio γ 1 = 1 := by
    unfold ratio
    rw [show (γ+1)*1+(γ-1)=(γ-1)*1+(γ+1) by ring,div_self (by linarith only [hg])]
  simp [entropy,h]

theorem positive {γ t : ℝ} (hg : 1 < γ) (ht : 1 < t) : 0 < entropy γ t := by
  rw [← one hg]
  exact strict hg le_rfl ht

end Kasumi.ShockEntropy
#print axioms Kasumi.ShockEntropy.bisect
#print axioms Kasumi.ShockEntropy.logs
#print axioms Kasumi.ShockEntropy.factors
#print axioms Kasumi.ShockEntropy.coeff_pos
#print axioms Kasumi.ShockEntropy.coeff_anti
#print axioms Kasumi.ShockEntropy.log_ratio
#print axioms Kasumi.ShockEntropy.log_pressure
#print axioms Kasumi.ShockEntropy.coeff_identity
#print axioms Kasumi.ShockEntropy.local_bounds
#print axioms Kasumi.ShockEntropy.cube_bounds
#print axioms Kasumi.ShockEntropy.cubic
#print axioms Kasumi.ShockEntropy.strict
#print axioms Kasumi.ShockEntropy.one
#print axioms Kasumi.ShockEntropy.positive
