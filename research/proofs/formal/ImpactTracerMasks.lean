import ImpactTracerRows

/-! The gas occupies the left side of a moving contact. The solid
begins at the image of the original plate face. These descriptions
also agree at the collision times and at the contact traces. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) (ψ : Scalar)

def gasTrace :=
  massTrace ψ w.start 0 (initialGas w) + massTrace ψ 0 w.finish w.gas

def solidTrace :=
  massTrace ψ w.start S.arrive (sheet d b i (support w)) +
    massTrace ψ S.arrive w.finish (sheet d b i (moving w))

def gasMask : Scalar :=
  Entropy.across 0 (Entropy.beside (still 0) (massWork ψ (initialGas w)) 0)
    (Entropy.beside (path 0 0 S.water.v) (massWork ψ w.gas) 0)

def solidMask : Scalar :=
  Entropy.across S.arrive
    (Entropy.beside (still S.depth) 0 (massWork ψ (sheet d b i (support w))))
    (Entropy.beside (aligned S) 0 (massWork ψ (sheet d b i (moving w))))

theorem material_work (m : Matter) (z : X) :
    Wedge.work ψ (materialMass d w b i m) z =
      if S.material z = m then Wedge.work ψ (mass (field d w b i z)) z else 0 := by
  by_cases he : S.material z = m <;> simp [Wedge.work,materialMass,he]

theorem gas_until_wall (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) w.finish) :
    S.water.v * t ≤ wall S t := by
  by_cases ha : t ≤ S.arrive
  · rw [wall,max_eq_right (sub_nonpos.mpr ha),mul_zero,add_zero]
    exact (mul_le_mul_of_nonneg_left ha S.water.pos.le).trans (sub_pos.mp S.compressed).le
  have h := Row.ordered (Window.liquid_valid w) t ⟨(not_le.mp ha).le,ht.2⟩
  rw [Window.liquid_ends.1,Window.liquid_ends.2.1,path_pos,path_pos,zero_add,sub_zero] at h
  rwa [wall,max_eq_left (sub_nonneg.mpr (not_le.mp ha).le)]

theorem gas_inside (h : S.Oriented) :
    Ordered 0 w.finish (path 0 0 S.water.v) (still w.right) := by
  intro t ht
  rw [path_pos,zero_add,sub_zero]
  refine (gas_until_wall w t ht).trans ?_
  by_cases ha : t ≤ S.arrive
  · rw [wall,max_eq_right (sub_nonpos.mpr ha),mul_zero,add_zero,still_pos]
    exact w.right_gt.le
  have k := Row.ordered (w.solid_valid h) t ⟨(not_le.mp ha).le,ht.2⟩
  change pos (path S.depth S.arrive S.speed) t ≤ pos (still w.right) t at k
  rwa [wall,max_eq_left (sub_nonneg.mpr (not_le.mp ha).le),←path_pos]

theorem gas_projection (z : X) (hz : z ∈ w.box) :
    Wedge.work ψ (materialMass d w b i .gas) z = gasMask w ψ z := by
  have e : S.material z = .gas → field d w b i z = w.field z := by
    intro hg
    have k := classification d w b i z hz
    rw [kind,hg] at k
    exact k
  rw [material_work]
  have ht := S.time_pos
  by_cases hi : z 0 ≤ 0
  · have hp := hi.trans ht.le
    by_cases hx : z 1 ≤ 0
    · have hg : S.material z = .gas := by simp [Stack.material,hp,hi,hx]
      rw [if_pos hg,e hg]
      simp only [Window.field,if_pos hp,if_pos hi,gasMask,Entropy.across,Entropy.beside,
        still_pos,if_pos hx,massWork,Window.before,Row.atPoint,Row.east]
      rfl
    simp [Stack.material,hp,hi,hx,gasMask,Entropy.across,Entropy.beside,still_pos]
    split <;> simp
  have hx := gas_until_wall w (z 0) ⟨(not_le.mp hi).le,hz.1.2⟩
  by_cases ha : z 0 ≤ S.arrive
  · rw [wall,max_eq_right (sub_nonpos.mpr ha),mul_zero,add_zero] at hx
    by_cases hm : z 1 ≤ S.water.v * z 0
    · have hs := hm.trans hx
      have hg : S.material z = .gas := by simp [Stack.material,ha,hi,hs,hm]
      rw [if_pos hg,e hg]
      simp only [Window.field,if_pos ha,if_neg hi,Window.during,Row.atPoint,Row.east,
        w.gas_ends.2.1,path_pos,sub_zero,zero_add,still_pos,if_pos hs,if_pos hm,gasMask,
        Entropy.across,Entropy.beside,massWork]
    simp [Stack.material,ha,hi,hm,gasMask,Entropy.across,Entropy.beside,path_pos]
    split <;> simp
  rw [wall,max_eq_left (sub_nonneg.mpr (not_le.mp ha).le)] at hx
  by_cases hm : z 1 ≤ S.water.v * z 0
  · have hs := hm.trans hx
    have hg : S.material z = .gas := by simp [Stack.material,ha,hs,hm]
    rw [if_pos hg,e hg]
    simp only [Window.field,if_neg ha,Window.after,Row.atPoint,Row.east,w.gas_ends.2.1,
      Window.liquid_ends.2.1,path_pos,sub_zero,zero_add,if_pos hs,if_pos hm,gasMask,
      Entropy.across,Entropy.beside,if_neg hi,massWork]
  simp [Stack.material,ha,hi,hm,gasMask,Entropy.across,Entropy.beside,path_pos]
  split <;> simp

theorem solid_projection (z : X) (hz : z ∈ w.box) :
    Wedge.work ψ (materialMass d w b i .solid) z = solidMask d w b i ψ z := by
  have e : wall S (z 0) < z 1 → field d w b i z = plate d S.solid (plateSpeed S z) b := by
    intro hx
    have k := classification d w b i z hz
    rw [kind,(right_solid z S).mpr hx] at k
    exact k
  rw [material_work]
  simp only [right_solid,solidMask,Entropy.across,Entropy.beside,aligned,still_pos,path_pos]
  by_cases ht : z 0 ≤ S.arrive
  · have he : wall S (z 0) = S.depth := by
      rw [wall,max_eq_right (sub_nonpos.mpr ht),mul_zero,add_zero]
    rw [if_pos ht]
    rcases le_or_gt (z 1) S.depth with hx|hx
    · rw [he,if_neg (not_lt.mpr hx),if_pos hx]; rfl
    rw [if_pos (he.trans_lt hx),e (he.trans_lt hx),if_neg (not_le.mpr hx),
      plateSpeed,if_pos ht]
    rfl
  have he : wall S (z 0) = S.depth + S.speed * (z 0 - S.arrive) := by
    rw [wall,max_eq_left (sub_nonneg.mpr (not_le.mp ht).le)]
  rw [if_neg ht]
  rcases le_or_gt (z 1) (S.depth + S.speed * (z 0 - S.arrive)) with hx|hx
  · rw [he,if_neg (not_lt.mpr hx),if_pos hx]; rfl
  rw [if_pos (he.trans_lt hx),e (he.trans_lt hx),if_neg (not_le.mpr hx)]
  simp only [plateSpeed,if_neg ht,massWork,moving,sheet,Row.atPoint,Row.east,path_pos]
  split <;> rfl

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.material_work
#print axioms Kasumi.Impact.Solution.gas_until_wall
#print axioms Kasumi.Impact.Solution.gas_inside
#print axioms Kasumi.Impact.Solution.gas_projection
#print axioms Kasumi.Impact.Solution.solid_projection
