import BuriedFVVariance

/-! Coarse internal energy is biased upward at each instant but its increase is biased downward. -/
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

variable (b : ℝ → ℝ) (y : ℝ) (u : Admits a p)

def hidden (a : Range) (p α t : ℝ) := ∑ i, variance a p α t i
def varianceRate (a : Range) (p : ℝ) (i : I) :=
  j i*(p-1+8*(s i)^2*(1-seed a))

theorem variance_drop (a : Range) (p t r : ℝ) (i : I) :
    variance a p α r i - variance a p α t i = varianceRate a p i*(t-r) := by
  unfold variance lag varianceRate
  ring

include u in
theorem variance_decreases (i : I) : StrictAnti (fun t => variance a p α t i) := by
  intro r t hrt
  apply sub_pos.mp
  change 0 < variance a p α r i - variance a p α t i
  rw [variance_drop]
  have hs : 0 < 1-seed a := by linarith only [(seed_bounds a).2]
  have hp := sub_pos.mpr (strong u)
  exact mul_pos (mul_pos (SlipShock.j_pos i) (add_pos_of_pos_of_nonneg hp (by positivity))) (sub_pos.mpr hrt)

variable (ht : t ∈ Icc 0 (window a))
include ht
theorem hidden_identity :
    4*heatContent L hL (shadow a D (b y) α t)-(∑ i, energyStore u D b y α L hL i t) =
      hidden a p α t := by
  rw [heatContent,hidden,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [projection_identity D α L hL b y u ht,centered_read D α b y u ht]

theorem hidden_loss (p : ℝ) :
    hidden a p α t - hidden a p α 0 = projectionError a p t := by
  rw [projectionError,shadow_gain ht]
  norm_num [hidden,variance,Fin.sum_univ_three,j,s,lag,actual]
  ring

include u
theorem hidden_positive : 0 < hidden a p α t :=
  sum_pos (fun i _ => variance_pos α u ht i) univ_nonempty

theorem filtering (hp : 0 < t) :
    0 < hidden a p α t ∧ hidden a p α t < hidden a p α 0 ∧
    0 < changeProjected a t ∧ changeProjected a t < actual p t := by
  have hv := physical_gt u hp
  have he : changeProjected a t < actual p t :=
    (projection_drag ht hp).trans (by linarith only [hv,hp])
  refine ⟨hidden_positive α u ht,?_,?_,he⟩
  · rw [←sub_neg,hidden_loss α ht]
    exact sub_neg.mpr he
  rw [shadow_gain ht]
  exact mul_pos (by positivity) (seed_bounds a).1

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.variance_drop
#print axioms Kasumi.BuriedFV.variance_decreases
#print axioms Kasumi.BuriedFV.hidden_identity
#print axioms Kasumi.BuriedFV.hidden_loss
#print axioms Kasumi.BuriedFV.hidden_positive
#print axioms Kasumi.BuriedFV.filtering
