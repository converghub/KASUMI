import ImpactTwinSupport

/-! Axial velocity and density on the released side of the contact.
The affine velocity law extends to both edges, while the actual readings
continue as constants outside the fan. -/
noncomputable section
namespace Kasumi.Impact.Echo
open Coupled Wedge Film Set

def firstRay (S : Stack) := S.gas.rear S.liquid.load
def lastRay (S : Stack) := S.gas.tip S.liquid.load
def clipRay (S : Stack) (s : ℝ) := max (firstRay S) (min s (lastRay S))
def lineVelocity (S : Stack) := Fan.v S.gas.post S.gas.v
def lineDensity (S : Stack) := Fan.rho S.gas.post S.gas.v
def lineSound (S : Stack) := Fan.C S.gas.post S.gas.v
def normal (S : Stack) (s : ℝ) := lineVelocity S (clipRay S s)
def massDensity (S : Stack) (s : ℝ) := lineDensity S (clipRay S s)

variable {S T : Stack} {s : ℝ} {z : X}

theorem ray_order (S : Stack) : firstRay S ≤ lastRay S :=
  (S.gas.rear_order _).1

theorem ray_inner (h : s ∈ Icc (firstRay S) (lastRay S)) : clipRay S s = s := by
  rw [clipRay,min_eq_left h.2,max_eq_right h.1]

theorem ray_before (h : s ≤ firstRay S) : clipRay S s = firstRay S := by
  rw [clipRay,max_eq_left ((min_le_left _ _).trans h)]

theorem ray_after (h : lastRay S ≤ s) : clipRay S s = lastRay S := by
  rw [clipRay,min_eq_right h,max_eq_right (ray_order S)]

theorem ray_sound (h : S.gas.delta S.liquid.load < 0) (hs : s ≤ lastRay S) :
    0 < lineSound S s := by
  rw [lastRay,Incident.tip,if_pos h] at hs
  exact Fan.C_pos _ _ (S.gas.range _) hs

theorem line_start (h : S.gas.delta S.liquid.load < 0) :
    lineVelocity S (firstRay S) = S.gas.v ∧ lineDensity S (firstRay S) = S.gas.post.ρ := by
  rw [firstRay,S.gas.rear_fan _ h]
  exact ⟨(Fan.head_values _ _).2.1,(Fan.head_values _ _).2.2.1⟩

theorem line_end (h : S.gas.delta S.liquid.load < 0) :
    lineVelocity S (lastRay S) = S.water.v ∧
    lineDensity S (lastRay S) = (S.gas.out S.liquid.load).ρ := by
  rw [lastRay,Incident.tip,if_pos h,Incident.out,dif_pos h]
  have hv : S.water.v = Fan.uStar S.gas.post S.gas.v (S.gas.delta S.liquid.load) :=
    (S.gas.transmit_v _).trans (S.gas.speed_fan _ h.le)
  rw [hv]
  exact ⟨(Fan.tail_values _ _ (S.gas.range _)).1,(Fan.tail_values _ _ (S.gas.range _)).2.1⟩

theorem line_strict (S : Stack) : StrictMono (lineVelocity S) :=
  fun _ _ h => inc h (fun t _ => Fan.v_deriv _ _ t) (fun _ _ => Fan.slope_pos _)

theorem ray_sample (d : Setup) (u : Window S) (j i : Bool)
    (hn : S.gas.delta S.liquid.load < 0) (ht : 0 < z 0) (he : z 0 ≤ u.finish)
    (hr : z 1 = s * z 0) (hx : s ≤ S.water.v) :
    let B := sample (record d u) j i z
    B.v z 0 = normal S s ∧ B.ρ z = massDensity S s := by
  have hu := hr.trans_le (mul_le_mul_of_nonneg_right hx ht.le)
  rw [gas_sample d u j i hn ht he hu,normal,massDensity]
  dsimp only
  split
  · rename_i hv
    have hk : s ≤ lastRay S := (mul_le_mul_iff_of_pos_right ht).mp (hr.symm.trans_le hv)
    split
    · rename_i hl
      have h : s ≤ firstRay S := (mul_le_mul_iff_of_pos_right ht).mp (hr.symm.trans_le hl)
      rw [ray_before h]
      exact ⟨(line_start hn).1.symm,(line_start hn).2.symm⟩
    rename_i hl
    have h : firstRay S < s := (mul_lt_mul_iff_of_pos_right ht).mp
      ((lt_of_not_ge hl).trans_eq hr)
    rw [ray_inner ⟨h.le,hk⟩]
    change lineVelocity S (Fan.xi 0 0 z) = _ ∧ lineDensity S (Fan.xi 0 0 z) = _
    rw [Fan.xi,sub_zero,sub_zero,hr,mul_div_cancel_right₀ _ ht.ne']
    exact ⟨rfl,rfl⟩
  rename_i hv
  have h : lastRay S < s := (mul_lt_mul_iff_of_pos_right ht).mp
    ((lt_of_not_ge hv).trans_eq hr)
  rw [ray_after h.le]
  exact ⟨(S.gas.transmit_v _).symm.trans (line_end hn).1.symm,(line_end hn).2.symm⟩

end Kasumi.Impact.Echo
#print axioms Kasumi.Impact.Echo.ray_order
#print axioms Kasumi.Impact.Echo.ray_inner
#print axioms Kasumi.Impact.Echo.ray_before
#print axioms Kasumi.Impact.Echo.ray_after
#print axioms Kasumi.Impact.Echo.ray_sound
#print axioms Kasumi.Impact.Echo.line_start
#print axioms Kasumi.Impact.Echo.line_end
#print axioms Kasumi.Impact.Echo.line_strict
#print axioms Kasumi.Impact.Echo.ray_sample
