import FanMarker

noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open Buried (Train testSum)
open BuriedWeak (times Index site finish boundary ok)
open BuriedFV (lower_admits upper_admits)
variable {a : Range} {p q x t : ℝ} (hp : Admits a p) (hq : Admits a q) (hle : p ≤ q)
  (ht : t ∈ times a)

def excursion (a : Range) (p q : ℝ) := lever a p*(upstream q-upstream p)

include hp hq hle

theorem excursion_nonneg : 0 ≤ excursion a p q :=
  mul_nonneg (lever_pos hp).le (sub_nonneg.mpr (up_order hp hq hle))

include ht

theorem advected_order (hx : 0 ≤ x) : advected a p t x ≤ advected a q t x := by
  have hv : 0 ≤ travel a t x := by unfold travel; linarith only [hx,ht.1,window_pos a]
  exact max_le_max le_rfl (min_le_min
    (mul_le_mul_of_nonneg_right (comp_order hp hq hle) hx)
    (mul_le_mul_of_nonneg_right (up_order hp hq hle) hv))

theorem near_excursion (hx : x ≤ core a q t) :
    compressed q*x-compressed p*x ≤ excursion a p q := by
  rw [←sub_mul]
  exact (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr (comp_order hp hq hle))).trans
    ((core_gap hp hq hle ht).trans
      (mul_le_mul_of_nonneg_right (lever_bound hp) (sub_nonneg.mpr (up_order hp hq hle))))

omit ht in
theorem feed_excursion (hx : x ≤ meet a p t) :
    upstream q*travel a t x-upstream p*travel a t x ≤ excursion a p q := by
  have he : travel a t x ≤ lever a p := by
    rw [←at_meet a p t]
    unfold travel
    linarith only [hx]
  rw [←sub_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (up_order hp hq hle))

omit ht hle in
theorem guard_excursion (hx : meet a p t ≤ x) :
    upstream q*travel a t x-sideLoad a t x ≤ excursion a p q := by
  have he := travel_load hp t
  unfold excursion
  rw [←at_meet a p t]
  unfold travel sideLoad at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left hx (Buried.lower_density hq).le]

omit ht in
theorem outer_excursion (hx : core a p t ≤ x) :
    upstream q*travel a t x-advected a p t x ≤ excursion a p q := by
  rcases le_total x (meet a p t) with h|h
  · rw [marker_inlet hp hx h]
    exact feed_excursion hp hq hle h
  rw [marker_guard hp h]
  exact guard_excursion hp hq h

theorem cross_excursion (hl : core a q t ≤ x) (hu : x ≤ core a p t) :
    upstream q*travel a t x-compressed p*x ≤ excursion a p q := by
  rcases le_total (upstream q) (compressed p) with h|h
  · have he := travel_shock hq t
    have hn := near_excursion hp hq hle ht (le_refl (core a q t))
    unfold travel at he ⊢
    linarith only [he,hn,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)]
  have he := travel_shock hp t
  have hn := feed_excursion hp hq hle (Buried.partition hp ht).2.1.le
  unfold travel at he hn ⊢
  linarith only [he,hn,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h)]

theorem excursion_bound (hx : 0 ≤ x) :
    |marker a q t x-marker a p t x| ≤ excursion a p q := by
  unfold marker
  split
  · rw [abs_of_nonneg (sub_nonneg.mpr (advected_order hp hq hle ht hx)),sub_le_iff_le_add]
    refine max_le ?_ ?_
    · exact (le_max_left _ _).trans (le_add_of_nonneg_left (excursion_nonneg hp hq hle))
    rcases le_total (core a p t) x with h|h
    · exact (min_le_right _ _).trans (sub_le_iff_le_add.mp (outer_excursion hp hq hle h))
    rw [marker_core hp ht h]
    rcases le_total x (core a q t) with e|e
    · exact (min_le_left _ _).trans (sub_le_iff_le_add.mp (near_excursion hp hq hle ht e))
    exact (min_le_right _ _).trans (sub_le_iff_le_add.mp (cross_excursion hp hq hle ht e h))
  rw [sub_self,abs_zero]
  exact excursion_nonneg hp hq hle

end Kasumi.Fan
#print axioms Kasumi.Fan.excursion_nonneg
#print axioms Kasumi.Fan.advected_order
#print axioms Kasumi.Fan.near_excursion
#print axioms Kasumi.Fan.feed_excursion
#print axioms Kasumi.Fan.guard_excursion
#print axioms Kasumi.Fan.outer_excursion
#print axioms Kasumi.Fan.cross_excursion
#print axioms Kasumi.Fan.excursion_bound
