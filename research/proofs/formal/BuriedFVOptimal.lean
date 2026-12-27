import BuriedFVSharp

/-! The factor 64/833 is optimal simultaneously for the implicit, continuous and explicit results. Every smaller proposed factor fails on a range of positive width, for every nonempty positive-time schedule there. Conversely, no strictly positive uniform fraction is guaranteed. -/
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

open Topology Filter

theorem physical_gt (u : Admits a p) (ht : 0 < t) : 16*t < actual p t := by
  unfold actual
  linarith only [mul_lt_mul_of_pos_right (strong u) ht]

theorem physical_positive (u : Admits a p) (ht : 0 < t) : 0 < actual p t :=
  lt_trans (by positivity) (physical_gt u ht)

theorem fraction_ceiling (w : Schedule a H) (u : Admits a p) (ht : 0 < H.sum) :
    changeU a predictor H < (64/833)*actual p H.sum :=
  (strict_heat w ht).upper.trans (mul_lt_mul_of_pos_left (physical_gt u ht) (by norm_num))

theorem lower_limit : ContinuousAt lowerRate 0 ∧ lowerRate 0 = 64/833 := by
  constructor
  · unfold lowerRate
    fun_prop (disch := norm_num)
  norm_num [lowerRate,kappa]

theorem ceiling_sharp {c : ℝ} (hc : c < 64/833) :
    ∃ A : Range, A.lo < A.hi ∧ ∀ p, Admits A p → ∀ H : List ℝ, Schedule A H →
      0 < H.sum → c*actual p H.sum < changeU A implicitStep H := by
  have hp : c < lowerRate 0 := hc.trans_eq lower_limit.2.symm
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), c < lowerRate x :=
    (lower_limit.1.eventually (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds
  have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,hc'⟩ := (hh.and he).exists
  let A : Range := ⟨1+x/2,1+x,by linarith,by linarith⟩
  refine ⟨A,show 1+x/2 < 1+x by linarith,?_⟩
  intro p u H w ht
  have hs := family_lower w u
  rw [show A.hi-1=x by change 1+x-1=x; ring] at hs
  exact (mul_lt_mul_of_pos_right hc' (physical_positive u ht)).trans_le hs

theorem floor_sharp {c : ℝ} (hc : 0 < c) :
    ∃ A : Range, A.lo < A.hi ∧ ∀ p, Admits A p → ∀ H : List ℝ, Schedule A H →
      0 < H.sum → changeU A predictor H < c*actual p H.sum := by
  have hx : 0 < 4/c := by positivity
  let A : Range := ⟨2,2+4/c,by norm_num,by linarith⟩
  have hs : 4*seed A < c := by
    rw [seed_limit]
    change 4*(1/(7+3*(2+4/c-1))) < c
    rw [←mul_div_assoc,mul_one,div_lt_iff₀ (by linarith)]
    field_simp
    linarith
  refine ⟨A,show 2 < 2+4/c by linarith,?_⟩
  intro p u H w ht
  have h1 : kappa*seed A^2 < 2*c := by
    have hv := seed_bounds A
    linarith only [hs,mul_lt_mul_of_pos_left (show seed A < 1 by linarith only [hv.2]) hv.1,
      mul_lt_mul_of_pos_right kappa_bounds.2 (sq_pos_of_pos hv.1)]
  apply (strict_heat w ht).forward.trans
  apply lt_trans _ (mul_lt_mul_of_pos_left (physical_gt u ht) hc)
  unfold cap
  linarith only [mul_lt_mul_of_pos_right h1 ht]

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.physical_gt
#print axioms Kasumi.BuriedFV.physical_positive
#print axioms Kasumi.BuriedFV.fraction_ceiling
#print axioms Kasumi.BuriedFV.lower_limit
#print axioms Kasumi.BuriedFV.ceiling_sharp
#print axioms Kasumi.BuriedFV.floor_sharp
