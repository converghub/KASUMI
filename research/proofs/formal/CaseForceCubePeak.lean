import CaseForceCubeFaithful

/-! The three largest absolute element continuity defects, including their
locations, are invariant over the entire faithful rounding family. Cellwise
triangle inequalities also cover intermediate values in the same boxes. -/
noncomputable section
namespace Kasumi.CaseForce.Cube
open Kasumi.PressureWork

def tailZ (i : Fin 116) : ℤ :=
  gather incoming width i.castSucc + gather outgoing width i.castSucc

def firstZ : ℤ := 144334139753892765818647865699651487103058515081448221977870336
def secondZ : ℤ := 95172165108894338181959051919226874555255247014779713182760960
def thirdZ : ℤ := 89725382303569116026064323572222076115778918570522219036803072

theorem leaders :
    0 < thirdZ ∧ thirdZ < secondZ ∧ secondZ < firstZ ∧
    (tailZ 77 = 0 ∧ cellZ 0 77 = firstZ) ∧
    (tailZ 24 = 0 ∧ cellZ 0 24 = secondZ) ∧
    (tailZ 75 = 0 ∧ cellZ 0 75 = thirdZ) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem remaining : every (fun i : Fin 116 => decide
    (i ≠ 77 → i ≠ 24 → i ≠ 75 → |cellZ 0 i| + tailZ i < thirdZ)) = true := by
  decide +kernel

theorem decode_add (x y : ℤ) : decode (x+y) = decode x + decode y := by
  rw [decode,Int.cast_add,add_div]
  rfl

theorem decode_abs (x : ℤ) : decode |x| = |decode x| := by
  rw [decode,decode,Int.cast_abs,abs_div,abs_of_pos scale_pos]

theorem gather_read {side : Edge → Cell} {fans : Fans} (h : testFans side fans = true)
    (i : Cell) :
    decode (gather fans width i) = ∑ e, if side e = i then decode (width e) else 0 := by
  rw [gather_eq h,decode,Int.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp only [Int.cast_zero,zero_mul,decode,div_eq_mul_inv]

def Box (u : Vec Edge) := ∀ e, |u e - field 0 e| ≤ decode (width e)

theorem cell_bound {u : Vec Edge} (hu : Box u) (i : Fin 116) :
    |residual u i - decode (cellZ 0 i)| ≤ decode (tailZ i) := by
  rw [←residual_eq,residual,residual,sub_sub_sub_cancel_right,←Pi.sub_apply,←map_sub,net,
      tailZ,decode_add,gather_read incoming_ok,gather_read outgoing_ok,←Finset.sum_add_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro e _
  have h := hu e
  have hp := (abs_nonneg _).trans h
  by_cases hd : cube.inc.dst e = i.castSucc <;> by_cases hs : cube.inc.src e = i.castSucc <;>
    simp [degreeWeight,model,hd,hs,Pi.sub_apply,h,hp,add_nonneg hp hp]
  rwa [abs_sub_comm]

theorem frozen_cell {u : Vec Edge} (hu : Box u) {i : Fin 116} {v : ℤ}
    (h : tailZ i = 0 ∧ cellZ 0 i = v) : residual u i = decode v := by
  have a := cell_bound hu i
  rw [h.1,h.2,show decode 0 = 0 by simp [decode]] at a
  exact sub_eq_zero.mp (abs_nonpos_iff.mp a)

theorem ranked : 0 < decode thirdZ ∧ decode thirdZ < decode secondZ ∧
    decode secondZ < decode firstZ :=
  ⟨by simpa only [decode,Int.cast_zero,zero_div] using decode_order leaders.1,
    decode_order leaders.2.1,decode_order leaders.2.2.1⟩

theorem leading_three {u : Vec Edge} (hu : Box u) :
    residual u 77 = decode firstZ ∧ residual u 24 = decode secondZ ∧
    residual u 75 = decode thirdZ ∧
    ∀ i : Fin 116, i ≠ 77 → i ≠ 24 → i ≠ 75 → |residual u i| < decode thirdZ := by
  refine ⟨frozen_cell hu leaders.2.2.2.1,frozen_cell hu leaders.2.2.2.2.1,
    frozen_cell hu leaders.2.2.2.2.2,fun i hi hj hk => ?_⟩
  have h : i ≠ 77 → i ≠ 24 → i ≠ 75 → |cellZ 0 i| + tailZ i < thirdZ :=
    of_decide_eq_true ((every_eq _).mp remaining i)
  have bound := decode_order (h hi hj hk)
  rw [decode_add,decode_abs] at bound
  have t := abs_sub_le (residual u i) (decode (cellZ 0 i)) 0
  rw [sub_zero,sub_zero] at t
  exact t.trans_lt ((add_le_add_right (cell_bound hu i) _).trans_lt
    ((add_comm _ _).trans_lt bound))

def peak (u : Vec Edge) := Finset.univ.sup' Finset.univ_nonempty
  (fun i : Fin 116 => |residual u i|)

theorem peak_box {u : Vec Edge} (hu : Box u) :
    peak u = decode firstZ ∧ residual u 77 = decode firstZ ∧
    ∀ i : Fin 116, i ≠ 77 → |residual u i| < decode firstZ := by
  obtain ⟨ha,hb,hc,hr⟩ := leading_three hu
  obtain ⟨h₀,h₁,h₂⟩ := ranked
  have hm (i : Fin 116) (hi : i ≠ 77) : |residual u i| < decode firstZ := by
    by_cases hj : i = 24
    · rw [hj,hb,abs_of_pos (h₀.trans h₁)]
      exact h₂
    by_cases hk : i = 75
    · rw [hk,hc,abs_of_pos h₀]
      exact h₁.trans h₂
    exact (hr i hi hj hk).trans (h₁.trans h₂)
  refine ⟨le_antisymm ?_ ?_,ha,hm⟩
  · apply Finset.sup'_le
    intro i _
    by_cases hi : i = 77
    · rw [hi,ha,abs_of_pos ((h₀.trans h₁).trans h₂)]
    exact (hm i hi).le
  · apply Finset.le_sup'_of_le _ (Finset.mem_univ (77:Fin 116))
    rw [ha,abs_of_pos ((h₀.trans h₁).trans h₂)]

theorem faithful_peak (u : Vec Edge) (h : FaithfulField u) :
    peak u = decode firstZ ∧ residual u 77 = decode firstZ ∧
    ∀ i : Fin 116, i ≠ 77 → |residual u i| < decode firstZ :=
  peak_box (width_bound h)

end Kasumi.CaseForce.Cube

#print axioms Kasumi.CaseForce.Cube.leaders
#print axioms Kasumi.CaseForce.Cube.remaining
#print axioms Kasumi.CaseForce.Cube.decode_add
#print axioms Kasumi.CaseForce.Cube.decode_abs
#print axioms Kasumi.CaseForce.Cube.gather_read
#print axioms Kasumi.CaseForce.Cube.cell_bound
#print axioms Kasumi.CaseForce.Cube.frozen_cell
#print axioms Kasumi.CaseForce.Cube.ranked
#print axioms Kasumi.CaseForce.Cube.leading_three
#print axioms Kasumi.CaseForce.Cube.peak_box
#print axioms Kasumi.CaseForce.Cube.faithful_peak
