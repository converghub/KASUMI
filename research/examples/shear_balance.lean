import shear_energy

noncomputable section
namespace Kasumi.Antiplane
open Set MeasureTheory

def totalStored (s : State) (t : ℝ) :=
  stored 4 (1/4) (-0.5) 0 s.u s.q t + stored 2 2 0 1 s.v s.σ t

def resistance (s : State) (t : ℝ) :=
  volumeWork (-0.5) 0 t (dragField 4 s.u) + volumeWork 0 1 t (dragField 2 s.v)

def fluidHeat (s : State) (t : ℝ) := volumeWork (-0.5) 0 t (relaxField (1/4) s.q)
def solidHeat (s : State) (t : ℝ) := volumeWork 0 1 t (relaxField 2 s.σ)
def friction (p : ℝ) (s : State) (t : ℝ) :=
  ∫ r in (0:ℝ)..t, slip p (s.u r 0) (s.v r 0)

variable {p t : ℝ} {s a b : State}

theorem slip_cont (h : Model p s) :
    Continuous (fun r => slip p (s.u r 0) (s.v r 0)) :=
  continuous_const.mul (((time_cont h.water.vel 0).sub (time_cont h.solid.vel 0)).pow 2)

theorem shear_balance (h : Model p s) (ht : t ∈ Icc (0:ℝ) 1) :
    totalStored s t + resistance s t + fluidHeat s t + solidHeat s t + friction p s t =
      totalStored s 0 := by
  have flux (v q : Field) (hv : Regular v) (hq : Regular q) (l r : ℝ) :
      IntervalIntegrable (fun z => v z r*q z r - v z l*q z l) volume 0 t :=
    (((time_cont hv r).mul (time_cont hq r)).sub
      ((time_cont hv l).mul (time_cont hq l))).intervalIntegrable _ _
  have hw := layer_balance h.water (by norm_num) (by norm_num) ht
  have hs := layer_balance h.solid (by norm_num) (by norm_num) ht
  have he := congrArg₂ (· + ·) hw hs
  dsimp only at he
  rw [← intervalIntegral.integral_add
    (flux _ _ h.water.vel h.water.stress (-0.5) 0) (flux _ _ h.solid.vel h.solid.stress 0 1)] at he
  have he' : (∫ z in (0:ℝ)..t, s.u z 0*s.q z 0 - s.u z (-0.5)*s.q z (-0.5) +
      (s.v z 1*s.σ z 1 - s.v z 0*s.σ z 0)) = -friction p s t := by
    rw [friction,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    intro z hz
    have hZ : z ∈ Icc (0:ℝ) 1 := ⟨hz.1,hz.2.trans ht.2⟩
    obtain ⟨hl,hr⟩ := h.load z hZ
    obtain ⟨hc,hf⟩ := h.coupling z hZ
    dsimp only
    rw [hl,hr,← hc,hf,slip]
    ring
  unfold totalStored resistance fluidHeat solidHeat
  linarith only [he,he']

theorem passive (hp : 0 ≤ p) (s : State) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ resistance s t ∧ 0 ≤ fluidHeat s t ∧ 0 ≤ solidHeat s t ∧ 0 ≤ friction p s t := by
  have hd : ∀ z ∈ Icc (0:ℝ) t, 0 ≤ damping z := fun z hz =>
    (show (0:ℝ) ≤ 0.5 by norm_num).trans (decay_range ⟨hz.1,hz.2.trans ht.2⟩).2.1.1
  refine ⟨add_nonneg ?_ ?_,?_,?_,?_⟩
  all_goals first
    | apply positive_work (by norm_num) ht.1
      intro z hz X _
      have h := hd z hz
      dsimp [dragField,drag,relaxField,relax]
      positivity
    | exact intervalIntegral.integral_nonneg ht.1 fun _ _ => mul_nonneg hp (sq_nonneg _)

theorem contraction (hp : 0 ≤ p) (ha : Model p a) (hb : Model p b)
    (ht : t ∈ Icc (0:ℝ) 1) :
    totalStored (diffState a b) t ≤ totalStored (diffState a b) 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := passive hp (diffState a b) ht
  linarith only [h₁,h₂,h₃,h₄,shear_balance (model_sub ha hb) ht]

end Kasumi.Antiplane
end
#print axioms Kasumi.Antiplane.slip_cont
#print axioms Kasumi.Antiplane.shear_balance
#print axioms Kasumi.Antiplane.passive
#print axioms Kasumi.Antiplane.contraction
