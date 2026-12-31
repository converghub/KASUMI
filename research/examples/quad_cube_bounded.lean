import quad_cube_optimal
import quad_cube_graph

/-! Minimax cubature with both an amplitude and a Lipschitz bound.
Clipped graph heights reduce integration of a known two-state jump to
this problem on the transverse base, without assuming the graph stays in
the box. The scalar and height rules have rational implementations. -/
noncomputable section

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


namespace Bounded
variable {B L ε r h : ℝ}

/-- Inside this radius the noisy data can improve the pointwise
worst case error, outside it the amplitude bound suffices. -/
def radius (h B L ε : ℝ) :=
  if B ≤ ε then 0 else if L*h+ε ≤ B then h else (B-ε)/L

theorem radius_spec (hh : 0 ≤ h) (B : ℝ) (hl : 0 ≤ L) (ε : ℝ) :
    0 ≤ radius h B L ε ∧ radius h B L ε ≤ h ∧
    L * radius h B L ε + min ε B ≤ B ∧
    (radius h B L ε = h ∨ L * radius h B L ε + min ε B = B) ∧
    (B ≤ ε → radius h B L ε = 0) := by
  by_cases hc : B ≤ ε
  · rw [radius,if_pos hc,min_eq_right hc,mul_zero,zero_add]
    exact ⟨le_rfl,hh,le_rfl,Or.inr rfl,fun _ => rfl⟩
  rw [radius,if_neg hc,min_eq_left (not_le.mp hc).le]
  by_cases hd : L*h + ε ≤ B
  · rw [if_pos hd]
    exact ⟨hh,le_rfl,hd,Or.inl rfl,fun u => (hc u).elim⟩
  have hp : 0 < L := by
    by_contra hh'
    have hz := le_antisymm (not_lt.mp hh') hl
    rw [hz,zero_mul,zero_add] at hd
    exact hd (not_le.mp hc).le
  rw [if_neg hd,mul_div_cancel₀ _ hp.ne',sub_add_cancel]
  exact ⟨div_nonneg (sub_nonneg.mpr (not_le.mp hc).le) hp.le,
    (div_le_iff₀ hp).mpr (by rw [mul_comm];exact (sub_le_iff_le_add).mpr (not_le.mp hd).le),
    le_rfl,Or.inr rfl,fun u => (hc u).elim⟩

def useValue (B ε y : ℝ) := if B ≤ ε then 0 else y

def inner (c : Space n) (r y : ℝ) := (closedBall c r).indicator (fun _ => y)

def errorDensity (c : Space n) (r L e : ℝ) (x : Space n) :=
  (L*r+e) + (closedBall c r).indicator (fun z => L * (dist z c - r)) x

def cellCost (n : ℕ) (h r L e : ℝ) :=
  (2*h)^n * (L*r+e) + (2*r)^n * (L * (meanDist n r - r))

theorem cell_inside (hr : 0 < R) (hn : 0 < N) (j : Tile n N) (hs : r ≤ R/N) :
    (cell R j ∩ closedBall (center R j) r : Set (Space n)) =ᵐ[volume] closedBall (center R j) r := by
  filter_upwards [cell_ball hr hn j] with x hx
  apply propext
  change x ∈ cell R j ∧ x ∈ closedBall (center R j) r ↔ x ∈ closedBall (center R j) r
  exact ⟨And.right, fun hx' => ⟨Eq.mpr hx (closedBall_subset_closedBall hs hx'),hx'⟩⟩

theorem const_int (hr : 0 < R) (hn : 0 < N) (j : Tile n N) (c : ℝ) :
    IntegrableOn (fun _ => c) (cell R j) :=
  integrableOn_const.mpr (.inr (cell_finite hr hn j))

theorem inner_int (hr : 0 < R) (hn : 0 < N) (j : Tile n N) (r y : ℝ) :
    IntegrableOn (inner (center R j) r y) (cell R j) :=
  (const_int hr hn j y).indicator measurableSet_closedBall

theorem inner_value (hr : 0 < R) (hn : 0 < N) (j : Tile n N)
    (hs : 0 ≤ r) (hh : r ≤ R/N) (y : ℝ) :
    (∫ x in cell R j, inner (center R j) r y x) = (2*r)^n * y := by
  unfold inner
  rw [setIntegral_indicator measurableSet_closedBall,
    setIntegral_congr_set (cell_inside hr hn j hh),setIntegral_const,smul_eq_mul,ball_real _ hs]

theorem correction_int (hr : 0 < R) (j : Tile n N) (r L : ℝ) :
    IntegrableOn (fun x => L * (dist x (center R j) - r)) (cell R j) := by
  have hc : Continuous (fun x => L * (dist x (center R j) - r)) :=
    continuous_const.mul ((continuous_id'.dist continuous_const).sub continuous_const)
  exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ((cell_subset hr j).trans (box_in_ball hr.le))

theorem correction_value (c : Space n) (hs : 0 ≤ r) (L : ℝ) :
    (∫ x in closedBall c r, L * (dist x c - r)) =
      (2*r)^n * (L * (meanDist n r - r)) := by
  have hd : IntegrableOn (fun x => dist x c) (closedBall c r) :=
    (continuous_id'.dist continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hc : IntegrableOn (fun _ => r) (closedBall c r) :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  rw [integral_const_mul,integral_sub hd hc,moment c hs,setIntegral_const,ball_real _ hs,
    smul_eq_mul]
  ring

theorem density_int (hr : 0 < R) (hn : 0 < N) (j : Tile n N) (r L e : ℝ) :
    IntegrableOn (errorDensity (center R j) r L e) (cell R j) :=
  (const_int hr hn j _).add ((correction_int hr j r L).indicator measurableSet_closedBall)

theorem density_value (hr : 0 < R) (hn : 0 < N) (j : Tile n N) (hs : 0 ≤ r)
    (hh : r ≤ R/N) (L e : ℝ) :
    (∫ x in cell R j, errorDensity (center R j) r L e x) = cellCost n (R/N) r L e := by
  unfold errorDensity
  rw [integral_add (const_int hr hn j _) ((correction_int hr j r L).indicator
    measurableSet_closedBall),setIntegral_indicator measurableSet_closedBall,
    setIntegral_congr_set (cell_inside hr hn j hh),correction_value _ hs,
    setIntegral_const,smul_eq_mul,cell_real hr hn,weight,step,mul_div_assoc]
  rfl

end Bounded

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


namespace Bounded
variable {B L ε : ℝ} {f : Space n → ℝ} {y : Tile n N → ℝ}

/-- The estimator is a simple change of the weight, with a possible
fallback to zero when the noise is as large as the amplitude. -/
def rule (R B L ε : ℝ) (y : Tile n N → ℝ) :=
  ∑ j, (2 * radius (R/N) B L ε)^n * useValue B ε (y j)

def cost (n N : ℕ) (R B L ε : ℝ) :=
  (N:ℝ)^n * cellCost n (R/N) (radius (R/N) B L ε) L (min ε B)

theorem pointwise (hr : 0 < R) (hn : 0 < N) (hl : 0 ≤ L) {j : Tile n N} {x : Space n}
    (hx : x ∈ cell R j) {v y : ℝ} (hv : |v| ≤ B)
    (hy : |v-y| ≤ L * dist x (center R j) + ε) :
    |v - inner (center R j) (radius (R/N) B L ε) (useValue B ε y) x| ≤
      errorDensity (center R j) (radius (R/N) B L ε) L (min ε B) x := by
  let r := radius (R/N) B L ε
  obtain ⟨_,_,_,he,hzero⟩ := radius_spec (show 0 ≤ R/(N:ℝ) by positivity) B hl ε
  unfold inner errorDensity
  by_cases ha : x ∈ closedBall (center R j) r
  · rw [indicator_of_mem ha,indicator_of_mem ha]
    by_cases h : B ≤ ε
    · rw [useValue,if_pos h,min_eq_right h,sub_zero,hzero h]
      exact hv.trans (by linarith only [mul_nonneg hl (dist_nonneg (x:=x) (y:=center R j))])
    rw [useValue,if_neg h,min_eq_left (not_le.mp h).le]
    linarith only [hy]
  rw [indicator_of_not_mem ha,indicator_of_not_mem ha,sub_zero,add_zero]
  rcases he with he|he
  · exact (ha (mem_closedBall.mpr ((center_dist hr hn hx).trans_eq he.symm))).elim
  rwa [he]

theorem upper (hr : 0 < R) (hn : 0 < N) (hl : 0 ≤ L)
    (hb : ∀ x ∈ closedBall 0 R, |f x| ≤ B)
    (h : ∀ x ∈ closedBall 0 R, ∀ z ∈ closedBall 0 R, |f x - f z| ≤ L*dist x z)
    (he : ∀ j, |f (center R j) - y j| ≤ ε) :
    |(∫ x in closedBall 0 R, f x) - rule R B L ε y| ≤ cost n N R B L ε := by
  let r := radius (R/N) B L ε
  obtain ⟨hs,hh,_⟩ := radius_spec (show 0 ≤ R/(N:ℝ) by positivity) B hl ε
  have hf := (lipschitz_int hl h).mono_set (box_in_ball hr.le)
  rw [← setIntegral_congr_set (f:=f) (box_ball _ hr.le),piecewise hr hn hf,
    rule,← Finset.sum_sub_distrib]
  have eq : cost n N R B L ε = ∑ _j : Tile n N, cellCost n (R/N) r L (min ε B) := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_pow]
    rfl
  rw [eq]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro j _
  have sub : cell R j ⊆ closedBall 0 R := (cell_subset hr j).trans (box_in_ball hr.le)
  rw [← inner_value hr hn j hs hh,← density_value hr hn j hs hh,
    ← integral_sub (hf.mono_set (cell_subset hr j)) (inner_int hr hn j _ _),
    ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (density_int hr hn j _ _ _)
  filter_upwards [ae_restrict_mem (cell_measurable R j)] with x hx
  rw [Real.norm_eq_abs]
  exact pointwise hr hn hl hx (hb x (sub hx)) ((abs_sub_le _ (f (center R j)) _).trans
    (add_le_add (h x (sub hx) _ (sub (center_mem hr hn j))) (he j)))

end Bounded

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


namespace Bounded
open Optimal

variable {ι : Type*} [Fintype ι] {r B L ε : ℝ}

theorem mixed_tail (n : ℕ) (hr : 0 ≤ r) (a m : ℝ) :
    (∫ s in Ioc 0 r, a - m * (2*s)^n) =
      a * r + m * (2*r)^n * (meanDist n r - r) := by
  have eq : (fun s : ℝ => a - m * (2*s)^n) =
      fun s => (a - m * (2*r)^n) + (m * (2*r)^n - m * (2*s)^n) := by
    funext s
    ring
  have ht : Continuous (fun s : ℝ => m * (2*r)^n - m * (2*s)^n) :=
    continuous_const.sub (continuous_const.mul ((continuous_const.mul continuous_id').pow _))
  rw [eq,integral_add continuous_const.integrableOn_Ioc ht.integrableOn_Ioc,
    tail_integral n hr m,← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem tent_truncated (hr : 0 < R) (hs : 0 ≤ r) (hc : Fintype.card ι ≤ N^n)
    (p : ι → Space n) :
    (2*R)^n * r + (N:ℝ)^n * (2*r)^n * (meanDist n r - r) ≤
      ∫ x in closedBall 0 R, tent r p x := by
  have hi : IntegrableOn (tent r p) (closedBall 0 R) :=
    (tent_cont _ _).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  rw [Integrable.integral_eq_integral_Ioc_meas_le (M:=r) hi
    (Filter.Eventually.of_forall (tent_nonneg hs p))
    (Filter.Eventually.of_forall (tent_le _ p)),← mixed_tail n hs]
  have hc' : (Fintype.card ι:ℝ) ≤ (N:ℝ)^n := by exact_mod_cast hc
  have hf : Continuous (fun s : ℝ => (2*R)^n - (N:ℝ)^n * (2*s)^n) :=
    continuous_const.sub (continuous_const.mul ((continuous_const.mul continuous_id').pow _))
  refine setIntegral_mono_on hf.integrableOn_Ioc (tail_int _ _ _) measurableSet_Ioc ?_
  intro s h
  have hs' := h.1
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hc' (by positivity)) _)
    (tail_lb hr.le p h)

def witness (R B L ε : ℝ) (N : ℕ) (p : ι → Space n) (x : Space n) :=
  L * tent (radius (R/N) B L ε) p x + min ε B

theorem witness_cont (R B L ε : ℝ) (N : ℕ) (p : ι → Space n) :
    Continuous (witness R B L ε N p) :=
  (continuous_const.mul (tent_cont _ _)).add continuous_const

theorem witness_lip (R B : ℝ) (hl : 0 ≤ L) (ε : ℝ) (N : ℕ) (p : ι → Space n)
    (x z : Space n) :
    |witness R B L ε N p x - witness R B L ε N p z| ≤ L * dist x z := by
  rw [witness,witness,add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_nonneg hl]
  exact mul_le_mul_of_nonneg_left (tent_lip _ _ _ _) hl

theorem witness_range (hr : 0 < R) (hn : 0 < N) (hb : 0 ≤ B) (hl : 0 ≤ L)
    (he : 0 ≤ ε) (p : ι → Space n) (x : Space n) : |witness R B L ε N p x| ≤ B := by
  obtain ⟨hs,_,h,_⟩ := radius_spec (show 0 ≤ R/(N:ℝ) by positivity) B hl ε
  have hh := add_nonneg (mul_nonneg hl (tent_nonneg hs p x)) (le_min he hb)
  rw [witness,abs_of_nonneg hh]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (tent_le _ p x) hl) _).trans h

theorem witness_zero (hr : 0 < R) (hn : 0 < N) (hb : 0 ≤ B) (hl : 0 ≤ L)
    (he : 0 ≤ ε) (p : ι → Space n) (j : ι) : |witness R B L ε N p (p j)| ≤ ε := by
  have hs := (radius_spec (show 0 ≤ R/(N:ℝ) by positivity) B hl ε).1
  rw [witness,tent_query hs,mul_zero,zero_add,abs_of_nonneg (le_min he hb)]
  exact min_le_left _ _

theorem witness_lb (hr : 0 < R) (hn : 0 < N) (hl : 0 ≤ L) (hc : Fintype.card ι ≤ N^n)
    (B ε : ℝ) (p : ι → Space n) :
    cost n N R B L ε ≤ ∫ x in closedBall 0 R, witness R B L ε N p x := by
  let r := radius (R/N) B L ε
  have hi : IntegrableOn (tent r p) (closedBall 0 R) :=
    (tent_cont _ _).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have he : IntegrableOn (fun _ => min ε B) (closedBall (0:Space n) R) :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hs := (radius_spec (show 0 ≤ R/(N:ℝ) by positivity) B hl ε).1
  have e : (N:ℝ)^n * (2*(R/N))^n = (2*R)^n := by
    rw [← mul_pow,← mul_div_assoc,mul_div_cancel₀ _ (show (N:ℝ) ≠ 0 by positivity)]
  unfold witness
  rw [integral_add (hi.const_mul _) he,integral_const_mul,setIntegral_const,smul_eq_mul,
    ball_real _ hr.le]
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left
    (tent_truncated hr hs hc p) hl) _)
  rw [cost,cellCost,mul_add,← mul_assoc,e]
  exact le_of_eq (by ring)

end Bounded

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


namespace Bounded
variable {ι : Type*} {B L ε m c b : ℝ} {T : (Space n → ℝ) → ℝ}

def Admissible (R B L : ℝ) (g : Space n → ℝ) :=
  Measurable g ∧ (∀ x ∈ closedBall 0 R, |g x| ≤ B) ∧
    (∀ x ∈ closedBall 0 R, ∀ z ∈ closedBall 0 R, |g x - g z| ≤ L * dist x z)

def Valid (R B L ε b : ℝ) (T : (Space n → ℝ) → ℝ)
    (q : (ι → ℝ) → ι → Space n) (a : (ι → ℝ) → ℝ) :=
  ∀ g : Space n → ℝ, Admissible R B L g → ∀ y : ι → ℝ,
    (∀ j, |g (q y j) - y j| ≤ ε) → |T g - a y| ≤ b

theorem attained (hr : 0 < R) (hn : 0 < N) (hl : 0 ≤ L) (ε : ℝ)
    (ht : ∀ g, Admissible R B L g → T g = c + m * ∫ x in closedBall 0 R, g x) :
    Valid (ι:=Tile n N) R B L ε (|m| * cost n N R B L ε) T
      (fun _ => center R) (fun y => c + m * rule R B L ε y) := by
  intro g hg y hy
  rw [ht _ hg,add_sub_add_left_eq_sub,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (upper hr hn hl hg.2.1 hg.2.2 hy) (abs_nonneg _)

theorem opposite {x : ℝ} (c m a : ℝ) (ha : |c+m*x - a| ≤ b)
    (hb : |c+m*(-x) - a| ≤ b) : |m| * x ≤ b := by
  apply le_trans (mul_le_mul_of_nonneg_left (le_abs_self x) (abs_nonneg _))
  rw [← abs_mul,abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hb).2]

theorem lower [Fintype ι] (hr : 0 < R) (hn : 0 < N) (hb : 0 ≤ B)
    (hl : 0 ≤ L) (he : 0 ≤ ε) (hc : Fintype.card ι ≤ N^n)
    (ht : ∀ g, Admissible R B L g → T g = c + m * ∫ x in closedBall 0 R, g x)
    {q : (ι → ℝ) → ι → Space n} {a : (ι → ℝ) → ℝ}
    (hv : Valid R B L ε b T q a) : |m| * cost n N R B L ε ≤ b := by
  let p := q 0
  let f := witness R B L ε N p
  have hp : Admissible R B L f :=
    ⟨(witness_cont _ _ _ _ _ _).measurable,
      fun x _ => witness_range hr hn hb hl he p x,
      fun x _ z _ => witness_lip _ _ hl _ _ _ x z⟩
  have hm : Admissible R B L (fun x => -f x) :=
    ⟨hp.1.neg,fun x hx => by rw [abs_neg];exact hp.2.1 x hx,
      fun x hx z hz => by rw [neg_sub_neg,abs_sub_comm];exact hp.2.2 x hx z hz⟩
  have hq (j : ι) : |f (q 0 j)| ≤ ε := witness_zero hr hn hb hl he p j
  have e₁ := hv _ hp 0 (fun j => by simpa only [Pi.zero_apply,sub_zero] using hq j)
  have e₂ := hv _ hm 0 (fun j => by simpa only [Pi.zero_apply,sub_zero,abs_neg] using hq j)
  rw [ht _ hp] at e₁
  rw [ht _ hm,integral_neg] at e₂
  exact (mul_le_mul_of_nonneg_left (witness_lb hr hn hl hc B ε p) (abs_nonneg m)).trans
    (opposite _ _ _ e₁ e₂)

/-- Matching upper and lower bounds with an amplitude constraint,
including saturation. A target affine in the integral is permitted. -/
theorem minimax_iff (hr : 0 < R) (hn : 0 < N) (hb : 0 ≤ B) (hl : 0 ≤ L) (he : 0 ≤ ε)
    (ht : ∀ g, Admissible R B L g → T g = c + m * ∫ x in closedBall 0 R, g x) :
    (∃ q : (Tile n N → ℝ) → Tile n N → Space n, ∃ a, Valid R B L ε b T q a) ↔
      |m| * cost n N R B L ε ≤ b := by
  constructor
  · rintro ⟨q,a,h⟩
    exact lower hr hn hb hl he (by simp [Tile,Fintype.card_fun]) ht h
  intro h
  exact ⟨fun _ => center R,fun y => c + m * rule R B L ε y,
    fun g hg y hy => (attained hr hn hl ε ht g hg y hy).trans h⟩

theorem scalar_iff (n : ℕ) (hr : 0 < R) (hn : 0 < N) (hb : 0 ≤ B) (hl : 0 ≤ L) (he : 0 ≤ ε) :
    (∃ q : (Tile n N → ℝ) → Tile n N → Space n, ∃ a, Valid R B L ε b
      (fun g => ∫ x in closedBall 0 R, g x) q a) ↔ cost n N R B L ε ≤ b := by
  simpa using minimax_iff (b:=b) (c:=0) (m:=1)
    (T:=fun g : Space n → ℝ => ∫ x in closedBall 0 R, g x) hr hn hb hl he
    (by intros; simp)

end Bounded

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


namespace Graph
variable {g : Space n → ℝ} {H η b : ℝ}

theorem lower_identity (i : Fin (n+1)) (hg : ∀ z ∈ box n R, |g z| ≤ R) :
    box (n+1) R ∩ lower i g = changed i g (fun _ => -R) ∩ proj i ⁻¹' box n R := by
  ext x
  constructor
  · rintro ⟨hx,hl⟩
    have hu := mem_univ_pi.mp hx i
    exact ⟨mem_symmDiff.mpr (Or.inl ⟨hl,not_le.mpr hu.1⟩),proj_box i hx⟩
  rintro ⟨hc,hp⟩
  have hb := abs_le.mp (hg (proj i x) hp)
  rcases mem_symmDiff.mp hc with ⟨hl,hu⟩|⟨hu,hl⟩
  · refine ⟨mem_univ_pi.mpr fun k => ?_,hl⟩
    by_cases hk : k = i
    · subst k
      exact ⟨not_le.mp hu,le_trans hl hb.2⟩
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hk
    exact mem_univ_pi.mp (show proj i x ∈ box n R from hp) l
  exact (hl (le_trans hu hb.1)).elim

theorem lower_volume (hr : 0 < R) (i : Fin (n+1)) (hg : Measurable g)
    (hf : IntegrableOn g (box n R)) (hb : ∀ z ∈ box n R, |g z| ≤ R) :
    volume.real (box (n+1) R ∩ lower i g) = (∫ z in box n R, g z) + (2*R)^n * R := by
  have h : (fun z => |g z - -R|) =ᵐ[volume.restrict (box n R)] fun z => g z + R := by
    filter_upwards [ae_restrict_mem (box_measurable n R)] with z hz
    rw [sub_neg_eq_add,abs_of_nonneg (neg_le_iff_add_nonneg.mp (abs_le.mp (hb z hz)).1)]
  have hi : IntegrableOn (fun _ => R) (box n R) :=
    integrableOn_const.mpr (.inr (by rw [box_volume n hr.le];exact ENNReal.ofReal_lt_top))
  have hm : Measurable (fun z => |g z - -R|) :=
    continuous_abs.measurable.comp (hg.sub measurable_const)
  rw [Measure.real,lower_identity i hb,fibre_volume i hg measurable_const (box_measurable _ _),
    ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      hm.aestronglyMeasurable,integral_congr_ae h,integral_add hf hi,setIntegral_const,
    smul_eq_mul,Measure.real,box_volume n hr.le,ENNReal.toReal_ofReal (by positivity)]

def target (i : Fin (n+1)) (R c d : ℝ) (g : Space n → ℝ) :=
  ∫ x in closedBall 0 R, piece i g (fun _ => c) (fun _ => d) x

def baseline (n : ℕ) (R c d : ℝ) := (2*R)^n * R * (c+d)

theorem graph_affine (hr : 0 < R) (i : Fin (n+1)) (c d : ℝ)
    (hl : 0 ≤ H) (hg : Bounded.Admissible R R H g) :
    target i R c d g = baseline n R c d + (c-d) * ∫ z in closedBall 0 R, g z := by
  have hf := (lipschitz_int hl hg.2.2).mono_set (box_in_ball hr.le)
  have hb : ∀ z ∈ box n R, |g z| ≤ R := fun _ hz => hg.2.1 _ (box_in_ball hr.le hz)
  have hi (y : ℝ) : IntegrableOn (fun _ => y) (box (n+1) R) :=
    integrableOn_const.mpr (.inr (by rw [box_volume _ hr.le];exact ENNReal.ofReal_lt_top))
  have hm := lower_meas i hg.1
  rw [target,← setIntegral_congr_set (f:=piece i g _ _) (box_ball _ hr.le),
    ← setIntegral_congr_set (f:=g) (box_ball _ hr.le),piece_eq,
    integral_add (hi _) ((hi (c-d)).indicator hm),setIntegral_indicator hm,
    setIntegral_const,setIntegral_const,lower_volume hr i hg.1 hf hb,
    smul_eq_mul,smul_eq_mul,Measure.real,box_volume _ hr.le,ENNReal.toReal_ofReal (by positivity),
    baseline,pow_succ]
  ring

/-- Integral of two known constant states separated by an unknown
bounded Lipschitz height. The observations are noisy height values. -/
theorem bounded_minimax (hr : 0 < R) (hn : 0 < N) (i : Fin (n+1)) (c d : ℝ)
    (hl : 0 ≤ H) (he : 0 ≤ η) :
    (∃ q : (Tile n N → ℝ) → Tile n N → Space n, ∃ a,
      Bounded.Valid R R H η b (target i R c d) q a) ↔
      |c-d| * Bounded.cost n N R R H η ≤ b :=
  Bounded.minimax_iff hr hn hr.le hl he (fun _ => graph_affine hr i c d hl)

end Graph

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


namespace Graph
variable {ι : Type*} {g : Space n → ℝ} {H η b : ℝ}

def clip (R s : ℝ) := max (min s R) (-R)

theorem clip_lip (R : ℝ) : LipschitzWith 1 (clip R) :=
  (LipschitzWith.id.min_const R).max_const (-R)

theorem clip_abs (R s t : ℝ) : |clip R s - clip R t| ≤ |s-t| := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (clip_lip R).dist_le_mul s t

theorem clip_range (hr : 0 ≤ R) (s : ℝ) : |clip R s| ≤ R :=
  abs_le.mpr ⟨le_max_right _ _,max_le (min_le_right _ _) (neg_le_self hr)⟩

theorem clip_decision {s x : ℝ} (hx : x ∈ Ioc (-R) R) : x ≤ clip R s ↔ x ≤ s := by
  rw [clip,le_max_iff,or_iff_left (not_le.mpr hx.1),le_min_iff,and_iff_left hx.2]

theorem target_clip (hr : 0 < R) (i : Fin (n+1)) (c d : ℝ) (g : Space n → ℝ) :
    target i R c d g = target i R c d (clip R ∘ g) := by
  unfold target
  rw [← setIntegral_congr_set (f:=piece i g _ _) (box_ball _ hr.le),
    ← setIntegral_congr_set (f:=piece i (clip R ∘ g) _ _) (box_ball _ hr.le)]
  apply setIntegral_congr_fun (box_measurable _ _)
  intro x hx
  simp only [piece,Function.comp_apply,clip_decision (mem_univ_pi.mp hx i)]

/-- A deterministic rule observing noisy heights. The graph need only
be Lipschitz over the base of the box and may leave it. -/
def HeightValid (i : Fin (n+1)) (R H η c d b : ℝ)
    (q : (ι → ℝ) → ι → Space n) (a : (ι → ℝ) → ℝ) :=
  ∀ g : Space n → ℝ, Measurable g →
    (∀ x ∈ closedBall 0 R, ∀ z ∈ closedBall 0 R, |g x-g z| ≤ H*dist x z) →
    ∀ y : ι → ℝ, (∀ k, |g (q y k)-y k| ≤ η) → |target i R c d g - a y| ≤ b

def heightRule (R H η c d : ℝ) (y : Tile n N → ℝ) :=
  baseline n R c d + (c-d) * Bounded.rule R R H η (clip R ∘ y)

theorem height_attained (hr : 0 < R) (hn : 0 < N) (i : Fin (n+1)) (c d : ℝ)
    (hl : 0 ≤ H) (η : ℝ) :
    HeightValid (ι:=Tile n N) i R H η c d (|c-d| * Bounded.cost n N R R H η)
      (fun _ => center R) (heightRule R H η c d) := by
  intro g hg hs y hy
  have had : Bounded.Admissible R R H (clip R ∘ g) :=
    ⟨(clip_lip R).continuous.measurable.comp hg,fun _ _ => clip_range hr.le _,
      fun x hx z hz => (clip_abs _ _ _).trans (hs x hx z hz)⟩
  rw [target_clip hr i c d g]
  exact Bounded.attained hr hn hl η (fun _ => graph_affine hr i c d hl)
    _ had (clip R ∘ y) (fun k => (clip_abs _ _ _).trans (hy k))

theorem height_lower [Fintype ι] (hr : 0 < R) (hn : 0 < N) (i : Fin (n+1)) (c d : ℝ)
    (hl : 0 ≤ H) (he : 0 ≤ η) (hc : Fintype.card ι ≤ N^n)
    {q : (ι → ℝ) → ι → Space n} {a : (ι → ℝ) → ℝ}
    (hv : HeightValid i R H η c d b q a) : |c-d| * Bounded.cost n N R R H η ≤ b :=
  Bounded.lower (q:=q) (a:=a) hr hn hr.le hl he hc (fun _ => graph_affine hr i c d hl)
    (fun g hg => hv g hg.1 hg.2.2)

/-- Exact worst case error over all measurable heights with a Lipschitz
bound on the base, with no amplitude or small-noise assumption. The
observations are heights, and both states are known constants. -/
theorem height_minimax_iff (hr : 0 < R) (hn : 0 < N) (i : Fin (n+1)) (c d : ℝ)
    (hl : 0 ≤ H) (he : 0 ≤ η) :
    (∃ q : (Tile n N → ℝ) → Tile n N → Space n, ∃ a, HeightValid i R H η c d b q a) ↔
      |c-d| * Bounded.cost n N R R H η ≤ b := by
  constructor
  · rintro ⟨q,a,h⟩
    exact height_lower hr hn i c d hl he (by simp [Tile,Fintype.card_fun]) h
  intro h
  exact ⟨fun _ => center R,heightRule R H η c d,
    fun g hg hs y hy => (height_attained hr hn i c d hl η g hg hs y hy).trans h⟩

end Graph

end Kasumi.Quadrature

namespace Kasumi.Quadrature
open Set MeasureTheory Metric
open scoped ENNReal

variable {R : ℝ} {n N : ℕ}


namespace Bounded

variable {L B ε : ℝ}

theorem cost_full (n : ℕ) (R : ℝ) (hn : 0 < N) (he : ε < B)
    (hs : L*(R/N)+ε ≤ B) :
    cost n N R B L ε = (2*R)^n * (L * meanDist n (R/N) + ε) := by
  have e : (N:ℝ)^n * (2*(R/N))^n = (2*R)^n := by
    rw [← mul_pow,← mul_div_assoc,mul_div_cancel₀ _ (show (N:ℝ) ≠ 0 by positivity)]
  rw [cost,cellCost,radius,if_neg (not_le.mpr he),if_pos hs,min_eq_left he.le,
    ← mul_add,← mul_assoc,e]
  ring

theorem cost_noise (n : ℕ) (R L : ℝ) (hn : 0 < N) (he : B ≤ ε) :
    cost n N R B L ε = (2*R)^n * B := by
  have e : (N:ℝ)^n * (2*(R/N))^n = (2*R)^n := by
    rw [← mul_pow,← mul_div_assoc,mul_div_cancel₀ _ (show (N:ℝ) ≠ 0 by positivity)]
  rw [cost,cellCost,radius,if_pos he,min_eq_right he,meanDist,mul_zero,mul_zero,sub_zero,
    mul_zero,mul_zero,mul_zero,add_zero,zero_add,← mul_assoc,e]

theorem rule_noise (R L : ℝ) (he : B ≤ ε) (y : Tile n N → ℝ) : rule R B L ε y = 0 := by
  simp [rule,useValue,he]

theorem rule_full (R : ℝ) (he : ε < B) (hs : L*(R/N)+ε ≤ B) (y : Tile n N → ℝ) :
    rule R B L ε y = midpoint R y := by
  simp only [rule,radius,useValue,if_neg (not_le.mpr he),if_pos hs,midpoint,
    weight,step,mul_div_assoc]

def radiusQ (h B L ε : ℚ) :=
  if B ≤ ε then 0 else if L*h+ε ≤ B then h else (B-ε)/L

def ruleQ (r B L ε : ℚ) (y : Tile n N → ℚ) :=
  ∑ j, (2 * radiusQ (r/N) B L ε)^n * (if B ≤ ε then 0 else y j)

def costQ (n N : ℕ) (r B L ε : ℚ) :=
  let h := r/N
  let s := radiusQ h B L ε
  (N:ℚ)^n * ((2*h)^n * (L*s + min ε B) +
    (2*s)^n * (L * (Graph.meanDistQ n s - s)))

theorem radius_cast (h B L ε : ℚ) : (radiusQ h B L ε:ℝ) = radius h B L ε := by
  have ha : (L:ℝ)*h + ε ≤ B ↔ L*h + ε ≤ B := by exact_mod_cast Iff.rfl
  by_cases h₁ : B ≤ ε <;> by_cases h₂ : L*h+ε ≤ B <;> simp [radiusQ,radius,ha,h₁,h₂]

theorem rule_cast (r B L ε : ℚ) (y : Tile n N → ℚ) :
    (ruleQ r B L ε y:ℝ) = rule r B L ε (fun j => (y j:ℝ)) := by
  by_cases h : B ≤ ε <;> simp [ruleQ,rule,radius_cast,useValue,h]

theorem cost_cast (n N : ℕ) (r B L ε : ℚ) :
    (costQ n N r B L ε:ℝ) = cost n N r B L ε := by
  simp [costQ,cost,cellCost,radius_cast,Graph.meanDist_cast]

theorem scalar_rational {r B L ε : ℚ} {f : Space n → ℝ} {y : Tile n N → ℚ}
    (hr : 0 < r) (hn : 0 < N) (hl : 0 ≤ L)
    (hb : ∀ x ∈ closedBall 0 r, |f x| ≤ B)
    (h : ∀ x ∈ closedBall 0 r, ∀ z ∈ closedBall 0 r, |f x - f z| ≤ (L:ℝ)*dist x z)
    (he : ∀ j, |f (toSpace (centerQ r j)) - (y j:ℝ)| ≤ ε) :
    |(∫ x in closedBall 0 r, f x) - (ruleQ r B L ε y:ℝ)| ≤ (costQ n N r B L ε:ℝ) := by
  rw [rule_cast,cost_cast]
  simp only [center_cast] at he
  exact upper (Rat.cast_pos.mpr hr) hn (Rat.cast_nonneg.mpr hl) hb h he

end Bounded

namespace Graph

def heightRuleQ (r H η c d : ℚ) (y : Tile n N → ℚ) :=
  (2*r)^n * r * (c+d) + (c-d) * Bounded.ruleQ r r H η (fun k => max (min (y k) r) (-r))

def heightCostQ (n N : ℕ) (r H η c d : ℚ) := |c-d| * Bounded.costQ n N r r H η

theorem heightRule_cast (r H η c d : ℚ) (y : Tile n N → ℚ) :
    (heightRuleQ r H η c d y:ℝ) = heightRule r H η c d (fun k => (y k:ℝ)) := by
  simp [heightRuleQ,heightRule,baseline,Bounded.rule_cast,clip,Function.comp_def]

theorem heightCost_cast (n N : ℕ) (r H η c d : ℚ) :
    (heightCostQ n N r H η c d:ℝ) = |(c:ℝ)-d| * Bounded.cost n N r r H η := by
  simp [heightCostQ,Bounded.cost_cast]

theorem height_rational {r H η : ℚ} {g : Space n → ℝ} {y : Tile n N → ℚ}
    (hr : 0 < r) (hn : 0 < N) (i : Fin (n+1)) (c d : ℚ) (hl : 0 ≤ H)
    (hg : Measurable g)
    (hs : ∀ x ∈ closedBall 0 r, ∀ z ∈ closedBall 0 r, |g x-g z| ≤ (H:ℝ)*dist x z)
    (he : ∀ k, |g (toSpace (centerQ r k)) - (y k:ℝ)| ≤ η) :
    |target i r c d g - (heightRuleQ r H η c d y:ℝ)| ≤
      (heightCostQ n N r H η c d:ℝ) := by
  rw [heightRule_cast,heightCost_cast]
  simp only [center_cast] at he
  exact height_attained (Rat.cast_pos.mpr hr) hn i c d (Rat.cast_nonneg.mpr hl) η
    g hg hs (fun k => (y k:ℝ)) he

end Graph

end Kasumi.Quadrature

end

#print axioms Kasumi.Quadrature.Bounded.radius_spec
#print axioms Kasumi.Quadrature.Bounded.cell_inside
#print axioms Kasumi.Quadrature.Bounded.const_int
#print axioms Kasumi.Quadrature.Bounded.inner_int
#print axioms Kasumi.Quadrature.Bounded.inner_value
#print axioms Kasumi.Quadrature.Bounded.correction_int
#print axioms Kasumi.Quadrature.Bounded.correction_value
#print axioms Kasumi.Quadrature.Bounded.density_int
#print axioms Kasumi.Quadrature.Bounded.density_value
#print axioms Kasumi.Quadrature.Bounded.pointwise
#print axioms Kasumi.Quadrature.Bounded.upper
#print axioms Kasumi.Quadrature.Bounded.mixed_tail
#print axioms Kasumi.Quadrature.Bounded.tent_truncated
#print axioms Kasumi.Quadrature.Bounded.witness_cont
#print axioms Kasumi.Quadrature.Bounded.witness_lip
#print axioms Kasumi.Quadrature.Bounded.witness_range
#print axioms Kasumi.Quadrature.Bounded.witness_zero
#print axioms Kasumi.Quadrature.Bounded.witness_lb
#print axioms Kasumi.Quadrature.Bounded.attained
#print axioms Kasumi.Quadrature.Bounded.opposite
#print axioms Kasumi.Quadrature.Bounded.lower
#print axioms Kasumi.Quadrature.Bounded.minimax_iff
#print axioms Kasumi.Quadrature.Bounded.scalar_iff
#print axioms Kasumi.Quadrature.Graph.lower_identity
#print axioms Kasumi.Quadrature.Graph.lower_volume
#print axioms Kasumi.Quadrature.Graph.graph_affine
#print axioms Kasumi.Quadrature.Graph.bounded_minimax
#print axioms Kasumi.Quadrature.Graph.clip_lip
#print axioms Kasumi.Quadrature.Graph.clip_abs
#print axioms Kasumi.Quadrature.Graph.clip_range
#print axioms Kasumi.Quadrature.Graph.clip_decision
#print axioms Kasumi.Quadrature.Graph.target_clip
#print axioms Kasumi.Quadrature.Graph.height_attained
#print axioms Kasumi.Quadrature.Graph.height_lower
#print axioms Kasumi.Quadrature.Graph.height_minimax_iff
#print axioms Kasumi.Quadrature.Bounded.cost_full
#print axioms Kasumi.Quadrature.Bounded.cost_noise
#print axioms Kasumi.Quadrature.Bounded.rule_noise
#print axioms Kasumi.Quadrature.Bounded.rule_full
#print axioms Kasumi.Quadrature.Bounded.radius_cast
#print axioms Kasumi.Quadrature.Bounded.rule_cast
#print axioms Kasumi.Quadrature.Bounded.cost_cast
#print axioms Kasumi.Quadrature.Bounded.scalar_rational
#print axioms Kasumi.Quadrature.Graph.heightRule_cast
#print axioms Kasumi.Quadrature.Graph.heightCost_cast
#print axioms Kasumi.Quadrature.Graph.height_rational
