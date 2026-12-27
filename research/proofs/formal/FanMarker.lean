import FanStation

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

def advected (a : Range) (p t x : ℝ) :=
  max (sideLoad a t x) (min (compressed p*x) (upstream p*travel a t x))
def marker (a : Range) (p t x : ℝ) := if x ≤ outer t then advected a p t x else 0

include hp
theorem upstream_on_core (h : x ≤ core a p t) :
    compressed p*x ≤ upstream p*travel a t x := by
  have he := travel_shock hp t
  unfold travel at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (Buried.compression (strong hp)).le)]

theorem upstream_off_core (h : core a p t ≤ x) :
    upstream p*travel a t x ≤ compressed p*x := by
  have he := travel_shock hp t
  unfold travel at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (Buried.compression (strong hp)).le)]

theorem before_guard (h : x ≤ meet a p t) : sideLoad a t x ≤ upstream p*travel a t x := by
  have he := travel_load hp t
  unfold travel sideLoad at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left h (Buried.lower_density hp).le]

theorem in_guard (h : meet a p t ≤ x) : upstream p*travel a t x ≤ sideLoad a t x := by
  have he := travel_load hp t
  unfold travel sideLoad at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left h (Buried.lower_density hp).le]

include ht
theorem marker_core (h : x ≤ core a p t) : advected a p t x=compressed p*x := by
  rw [advected,min_eq_left (upstream_on_core hp h)]
  apply max_eq_right
  have he := before_guard hp (Buried.partition hp ht).2.1.le
  rw [←travel_shock hp] at he
  have hv : 0 ≤ guard a-compressed p := by linarith only [Buried.spare hp,guard_pos a]
  unfold sideLoad at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left h hv]

omit ht in
theorem marker_inlet (hl : core a p t ≤ x) (hu : x ≤ meet a p t) :
    advected a p t x=upstream p*travel a t x := by
  rw [advected,min_eq_right (upstream_off_core hp hl),max_eq_right (before_guard hp hu)]

omit ht in
theorem marker_guard (hl : meet a p t ≤ x) : advected a p t x=sideLoad a t x := by
  rw [advected,max_eq_left ((min_le_right _ _).trans (in_guard hp hl))]

theorem calibration :
    marker a p t (station a t)=upstream p*lever a a.lo := by
  obtain ⟨h₁,h₂⟩ := feed_station hp ht
  rw [marker,if_pos (h₂.trans (Buried.partition hp ht).2.2.1.le),
    marker_inlet hp h₁.le h₂,station,at_meet]

end Kasumi.Fan
#print axioms Kasumi.Fan.upstream_on_core
#print axioms Kasumi.Fan.upstream_off_core
#print axioms Kasumi.Fan.before_guard
#print axioms Kasumi.Fan.in_guard
#print axioms Kasumi.Fan.marker_core
#print axioms Kasumi.Fan.marker_inlet
#print axioms Kasumi.Fan.marker_guard
#print axioms Kasumi.Fan.calibration
