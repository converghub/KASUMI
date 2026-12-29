import ImpactRelaxTrial

/-! An independent scalar certificate valid for arbitrarily large residuals.
Each signed conservative defect enters with the exact positive weight
(1+h)^(i−N). Summing absolute values also handles cancellations safely. -/
noncomputable section
namespace Kasumi.Impact.Relax
open Finset

def observed (h : ℝ) (w : ℕ → ℝ) (i : ℕ) := residual h (w i) (w (i+1))
def gain (h : ℝ) (N i : ℕ) := (1+h)^i / (1+h)^N
def influence (h : ℝ) (N : ℕ) (p : ℕ → ℝ) := ∑ i ∈ range N, gain h N i * p i
def velocityRadius (h : ℝ) (w : ℕ → ℝ) (N : ℕ) :=
  influence h N (fun i => |observed h w i|)

def Capped (h ε : ℝ) (w : ℕ → ℝ) (N : ℕ) :=
  ∀ i < N, |observed h w i| ≤ ε*h

def radius (h ε : ℝ) (N : ℕ) := ε - ε / (1+h)^N
def heatRadius (u h ε : ℝ) (N : ℕ) := radius h ε N * (2*be u h N + radius h ε N)

variable {u h ε : ℝ} {N : ℕ} {w : ℕ → ℝ}

theorem positive_gain (hh : 0 < h) (N i : ℕ) : 0 < gain h N i := by
  unfold gain
  positivity

theorem propagated (hh : 0 < h) (hw : w 0 = u) (N : ℕ) :
    influence h N (observed h w) = w N - be u h N := by
  let f := fun i : ℕ => (1+h)^i * w i / (1+h)^N
  have step (i : ℕ) : gain h N i * observed h w i = f (i+1) - f i := by
    unfold gain observed residual f
    rw [pow_succ]
    ring
  rw [influence,sum_congr rfl (fun i _ => step i),sum_range_sub]
  simp only [f,pow_zero,one_mul,hw,be,mul_div_cancel_left₀ _ (by positivity : (1+h)^N ≠ 0)]

theorem signed_heat (hh : 0 < h) (hw : w 0 = u) (N : ℕ) :
    (be u h N)^2 - (w N)^2 =
      let e := influence h N (observed h w)
      e * (e - 2*w N) := by
  rw [propagated hh hw]
  ring

theorem radius_bound (hh : 0 < h) (hw : w 0 = u) (N : ℕ) :
    |w N - be u h N| ≤ velocityRadius h w N := by
  rw [←propagated hh hw,influence]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun i _ => by rw [abs_mul,abs_of_pos (positive_gain hh N i)]

theorem observed_heat (hh : 0 < h) (hw : w 0 = u) (N : ℕ) :
    |(be u h N)^2 - (w N)^2| ≤
      velocityRadius h w N * (2*|w N| + velocityRadius h w N) := by
  have hr := radius_bound hh hw N
  have ha : |be u h N + w N| ≤ 2*|w N| + velocityRadius h w N := by
    have p := abs_le.mp hr
    apply abs_le.mpr
    constructor <;> linarith only [p,le_abs_self (w N),neg_le_abs (w N)]
  rw [sq_sub_sq,abs_mul,abs_sub_comm,mul_comm]
  exact mul_le_mul hr ha (abs_nonneg _) ((abs_nonneg _).trans hr)

theorem uniform_gain (hh : 0 < h) (ε : ℝ) (N : ℕ) :
    influence h N (fun _ => ε*h) = radius h ε N := by
  have hs : observed h (fun _ => ε) = fun _ => ε*h := by
    funext i
    unfold observed residual
    ring
  rw [←hs]
  exact propagated hh (w:=fun _ => ε) rfl N

theorem capped_bound (hh : 0 < h) (hc : Capped h ε w N) :
    velocityRadius h w N ≤ radius h ε N := by
  rw [←uniform_gain hh ε N]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hc i (mem_range.mp hi)) (positive_gain hh N i).le

theorem heat_bound (hu : 0 < u) (hh : 0 < h) (hw : w 0 = u) (hc : Capped h ε w N) :
    |(be u h N)^2 - (w N)^2| ≤ heatRadius u h ε N := by
  have hr := (radius_bound hh hw N).trans (capped_bound hh hc)
  have ha : |be u h N + w N| ≤ 2*be u h N + radius h ε N := by
    have p := abs_le.mp hr
    apply abs_le.mpr
    constructor <;> linarith only [p,be_pos hu hh N]
  rw [sq_sub_sq,abs_mul,abs_sub_comm,mul_comm]
  exact mul_le_mul hr ha (abs_nonneg _) ((abs_nonneg _).trans hr)

theorem simple_heat (hu : 0 < u) (hh : 0 < h) (he : 0 ≤ ε) (hw : Admissible u w N)
    (hc : Capped h ε w N) : |(be u h N)^2 - (w N)^2| ≤ 2*u*ε := by
  have hr := (radius_bound hh hw.1 N).trans (capped_bound hh hc)
  have he' : radius h ε N ≤ ε := sub_le_self _ (by positivity)
  have ha : |be u h N + w N| ≤ 2*u := by
    apply (abs_add_le _ _).trans
    linarith only [(admissible_be hu hh N).2 N le_rfl,hw.2 N le_rfl]
  rw [sq_sub_sq,abs_mul,abs_sub_comm]
  exact mul_le_mul ha (hr.trans he') (abs_nonneg _) (by positivity)

end Kasumi.Impact.Relax
#print axioms Kasumi.Impact.Relax.positive_gain
#print axioms Kasumi.Impact.Relax.propagated
#print axioms Kasumi.Impact.Relax.signed_heat
#print axioms Kasumi.Impact.Relax.radius_bound
#print axioms Kasumi.Impact.Relax.observed_heat
#print axioms Kasumi.Impact.Relax.uniform_gain
#print axioms Kasumi.Impact.Relax.capped_bound
#print axioms Kasumi.Impact.Relax.heat_bound
#print axioms Kasumi.Impact.Relax.simple_heat
