import BuriedFVDecay
import BuriedFVOrder

/-! The normalized time increments connect accumulated products to the rational explicit and implicit endpoints. -/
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

def increments (a : Range) (H : List ℝ) := H.map (scale a)

theorem increment_sum (a : Range) (H : List ℝ) : (increments a H).sum = scale a H.sum := by
  induction H with
  | nil => simp [scale,increments]
  | cons h H ih =>
    rw [List.sum_cons,scale_add,←ih]
    simp [increments]

theorem small_increments (w : Schedule a H) : Small (increments a H) := by
  refine ⟨List.forall_mem_map.mpr (fun t ht => scale_nonneg _ (w.nonneg t ht)),?_⟩
  rw [increment_sum]
  exact (window_clock (allowed_time w)).le

theorem gain_pair (a : Range) (H : List ℝ) :
    transfer (increments a H) = gain a implicitStep H*gain a predictor H := by
  induction H with
  | nil => simp [gain,transfer,increments]
  | cons h H ih =>
    have hh : transfer (increments a (h::H)) = pair (scale a h)*transfer (increments a H) :=
      by simp [transfer,increments]
    rw [hh,ih,gain_cons,gain_cons]
    simp only [pair,damping,div_eq_mul_inv]
    ring

variable (w : Schedule a H)
include w
theorem gain_gap : gain a implicitStep H - gain a predictor H ≤ P (increments a H) 2 :=
  by
    induction H with
    | nil => simp [gain,increments,P]
    | cons h H ih =>
      have he := envelope (earlier w)
      have hx := entry w List.mem_cons_self
      obtain ⟨hp,hq,hr,hs⟩ := local_envelope hx
      have hm : damping a implicitStep h-damping a predictor h =
          (scale a h)^2*damping a implicitStep h := by
        have hv := scale_nonneg a hx.1
        unfold damping
        field_simp
        ring
      have hw := ih (earlier w)
      have h1 : damping a predictor h ≤ 1 := hq.trans (hr.trans hs)
      have hu : 0 ≤ damping a implicitStep h-damping a predictor h :=
        sub_nonneg.mpr (hq.trans hr)
      rw [gain_cons,gain_cons,show increments a (h::H) = scale a h::increments a H by rfl,
        Pcons]
      linarith only [mul_le_mul_of_nonneg_left he.bounded hu,
        mul_le_mul_of_nonneg_left hw hp.le,
        mul_le_of_le_one_left (Pnonneg (small_increments (earlier w)) 2) h1,hm,
        mul_le_of_le_one_right (sq_nonneg (scale a h)) hs]

theorem gain_gap_lower :
    gain a predictor H *P (increments a H) 2 ≤ gain a implicitStep H - gain a predictor H := by
  induction H with
  | nil => simp [gain,increments,P]
  | cons h H ih =>
    have he := envelope (earlier w)
    have hx := entry w List.mem_cons_self
    obtain ⟨hp,hq,hr,_⟩ := local_envelope hx
    have hm : damping a implicitStep h-damping a predictor h =
        (scale a h)^2*damping a implicitStep h := by
      have hv := scale_nonneg a hx.1
      unfold damping
      field_simp
      ring
    have hw := ih (earlier w)
    have hu := hq.trans hr
    rw [gain_cons,gain_cons,show increments a (h::H) = scale a h::increments a H by rfl,Pcons]
    linarith only [congrArg (fun r => r * gain a predictor H) hm,
      mul_le_mul_of_nonneg_left hw (hp.le.trans hu),
      mul_le_mul_of_nonneg_right hu (mul_nonneg he.positive.le (sq_nonneg (scale a h))),
      mul_le_mul_of_nonneg_right hu (mul_nonneg he.positive.le
        (Pnonneg (small_increments (earlier w)) 2))]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.increment_sum
#print axioms Kasumi.BuriedFV.small_increments
#print axioms Kasumi.BuriedFV.gain_pair
#print axioms Kasumi.BuriedFV.gain_gap
#print axioms Kasumi.BuriedFV.gain_gap_lower
