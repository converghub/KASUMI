import PressureWorkCutoff

/-! Bounds on the two storage contributions and the subtracted squared distance. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable {L m s Y Q : ℝ} (hL : 0 < L) (hs : 0 < s) (hm : 0 < m)
  (hmin : ∀ i, 0 < g.s i → s ≤ g.s i)
  {t a p : Vec V}

include hL hs hmin
omit [Fintype E] in
theorem scaled_storage (b : Vec V) (hb : ∀ i, (L*S g t i)^2 ≤ (b i)^2)
    (hy : ∑ i, (b i)^2 ≤ Y) :
    sqN g.s t ≤ Y/(L^2*s) := by
  rw [le_div_iff₀ (by positivity),sq_sum,sum_mul]
  refine le_trans (sum_le_sum ?_) hy
  intro i _
  refine le_trans ?_ (hb i)
  rw [mem_S]
  rcases (g.nn i).eq_or_lt with h|h
  · simp [←h]
  nlinarith only [mul_le_mul_of_nonneg_left (hmin i h)
    (show 0 ≤ L^2*g.s i*(t i)^2 by positivity)]

def storageCap (p a : Vec V) (L Q s : ℝ) :=
  (Q^2+2*cuts g p a L*|Q|+cuts g p a L*denom g)/(denom g * L^2*s)

omit [Fintype E] in
theorem storage_bound (ha : CanAbsorb g a) (he : ∀ i, |productError g p a L i| ≤ 1) :
    sqN g.s (adjust g p a L (Q/denom g)) ≤ storageCap g p a L Q s := by
  refine le_trans (scaled_storage g hL hs hmin _ ?_ (summed g p a L Q he)) ?_
  · intro i
    rw [adjust_ok g p ha,mul_div_cancel₀ _ hL.ne']
  rw [storageCap]
  exact le_of_eq (by ring)

variable {f h : Vec E} (cert : Valid g p f h t) (hr : CanAbsorb g (B g h))

theorem reaction_cap {η : ℝ} (he : ∀ i, |productError g p a L i| ≤ η)
    (hv : Valid g p f h t) (hc : CanAbsorb g (B g h)) :
    sqN g.s (shift g t h 1) ≤
      (∑ i, (|saved g f a L i|+η)^2)/(L^2*s) := by
  refine scaled_storage g hL hs hmin (fun i => |saved g f a L i|+η) ?_ le_rfl
  intro i
  rw [full_shift g hv hc,←sq_abs]
  have hi := scaled_balance (L:=L) (a:=a) (f:=f) g p i
  have ht : L*balance g p f i = saved g f a L i + productError g p a L i := by
    linarith only [hi]
  rw [ht]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le ..).trans
    (add_le_add_left (he i) _)) _

include hm
omit hmin in
theorem separation_cap (H : Vec E) (hmax : ∀ i, g.s i ≤ s)
    (hr : CanAbsorb g (B g (moved H m L))) :
    (∑ i, (B g H i)^2)/((m*L)^2*s) ≤ ∑ i, (B g (moved H m L) i)^2/g.s i := by
  rw [div_le_iff₀ (by positivity),sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [←moved_row g hm hL i]
  rcases (g.nn i).eq_or_lt with hz|hp
  · simp [hr i hz.symm]
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_left (hmax i)
    (sq_nonneg (m*L*B g (moved H m L) i))]

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.scaled_storage
#print axioms Kasumi.PressureWork.storage_bound
#print axioms Kasumi.PressureWork.reaction_cap
#print axioms Kasumi.PressureWork.separation_cap
