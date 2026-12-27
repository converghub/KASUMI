import BuriedFVSigns

/-! The factor two is optimal even at a single fixed pressure range. The departure from that factor has a quantitative normalized leading coefficient of four thirds at small elapsed time. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

theorem small_schedule (a : Range) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : List ℝ, Schedule a H ∧ 0 < H.sum ∧ scale a H.sum < ε := by
  let u := min (window a) (ε/8)
  have hp : 0 < u := lt_min (window_pos a) (by positivity)
  refine ⟨[u],?_,by simpa using hp,?_⟩
  · constructor
    · simpa using hp.le
    simpa only [List.sum_singleton] using (min_le_left (window a) (ε/8))
  have hu : u ≤ ε/8 := min_le_right _ _
  simp only [List.sum_singleton,scale]
  rw [show kappa*u/density a=kappa/density a*u by ring]
  linarith only [mul_lt_mul_of_pos_right (scale_prop a) hp,hu,hε]

theorem factor_two (a : Range) {c : ℝ} :
    (∀ H : List ℝ, Schedule a H → 0 < H.sum → c*|timeError a H| ≤ iterError a H) ↔ c ≤ 2 := by
  refine ⟨fun he => ?_,fun hc J hw ht =>
    (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (signs hw ht).2.1.le⟩
  by_contra! hh
  have hv : 0 < c := by linarith
  obtain ⟨J,hw,ht,hs⟩ := small_schedule a (div_pos (sub_pos.mpr hh) hv)
  rw [lt_div_iff₀ hv] at hs
  obtain ⟨hn,_,hu⟩ := signs hw ht
  have hp : 0 < 1-scale a J.sum := by linarith only [window_clock (allowed_time hw)]
  have hx := mul_le_mul_of_nonneg_left (he J hw ht) hp.le
  have hd : 0 < |timeError a J| := abs_pos.mpr hn.ne
  linarith only [hu,hx,mul_lt_mul_of_pos_right hs hd]

theorem leading (w : Schedule a H) (ht : 0 < H.sum) :
    |(iterError a H+2*timeError a H)/(available a*P (increments a H) 3)-4/3| ≤
      11/3*scale a H.sum := by
  have hs := small_increments w
  have ht' := List.sum_nonneg hs.nonneg
  have hp := Ppos hs 3 (by rw [increment_sum]; exact scale_pos a ht)
  rw [bias_scale,mul_div_mul_left _ _ (available_pos a).ne',←increment_sum]
  apply abs_le.mpr
  constructor
  · linarith only [(le_div_iff₀ hp).mpr (bias_lower w)]
  have hu : (increments a H).sum^2 ≤ 11/3*(increments a H).sum := by
    linarith only [mul_le_mul_of_nonneg_right hs.upper ht',ht']
  have hh : bias a H / P (increments a H) 3 ≤ 4/3 + (increments a H).sum^2 :=
    (div_le_iff₀ hp).mpr (bias_upper w)
  linarith only [hh,hu]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.small_schedule
#print axioms Kasumi.BuriedFV.factor_two
#print axioms Kasumi.BuriedFV.leading
