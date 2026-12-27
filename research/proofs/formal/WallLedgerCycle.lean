import WallLedgerScalars
import Mathlib.Tactic.FinCases

/-! A four-face circulation on a 2 × 2 × 1 grid. Even an exactly
divergence-free stored vector and a pressure arbitrarily close to a
solution can occur with either sign of the kinetic excess. -/

noncomputable section
namespace Kasumi.WallLedger.Cycle
open Kasumi.WallLedger Kasumi.PressureWork

abbrev Four := Fin 4
def square : Mesh Four Four := grid ⟨id,![1,2,3,0]⟩
def input (w : ℝ) : Vec Four := ![1+4*w,1,1,1]
def pot (w e : ℝ) : Vec Four := ![e,3*w,2*w,w]
def flat (y : ℝ) : Vec Four := fun _ => y

theorem loop_closed (y : ℝ) : B square (flat y) = 0 := by
  funext i
  fin_cases i <;>
    simp (config := {decide := true}) [net,degreeWeight,grid,square,flat,Fin.sum_univ_succ]

theorem changed (w e : ℝ) :
    corrected square (input w) (pot w e) = ![1+w+e,1+w,1+w,1+w-e] := by
  funext i
  fin_cases i
  · change 1+4*w-1*(3*w-e) = 1+w+e
    ring
  · change 1-1*(2*w-3*w) = 1+w
    ring
  · change 1-1*(w-2*w) = 1+w
    ring
  · change 1-1*(e-w) = 1+w-e
    ring

theorem ideal (w : ℝ) : P square (input w) = flat (1+w) := by
  have hi : input w - J square (pot w 0) = flat (1+w) := by
    change corrected _ _ _ = _
    rw [changed]
    funext i
    fin_cases i <;> simp [flat]
  change face _ _ = _
  rw [face_unique _ _ _ (hi.symm ▸ loop_closed (1+w) : B square (input w-J square (pot w 0))=0),hi]

theorem numbers (w e y : ℝ) :
    pressureSq square (input w) (pot w e) = 2*e^2 ∧
    kinetic square (input w) (flat y) = 4*(y^2-(1+w)^2) ∧
    distanceSq square (input w) (flat y) = 4*(y-(1+w))^2 := by
  simp only [pressureSq,kinetic,distanceSq,changed,ideal,sq_sum]
  refine ⟨?_,?_,?_⟩ <;> norm_num [flat,R,square,grid,Fin.sum_univ_succ] <;> ring

/-- Superset of the binary16 numbers. Outside [1,2) we may even
allow arbitrary real values. -/
def candidates (z : ℝ) := z < 1 ∨ 2 ≤ z ∨ ∃ m : ℤ, z = (m:ℝ)/1024

def nearest16 (x y : ℝ) :=
  1 ≤ x ∧ 1 ≤ y ∧ y < 2 ∧ (∃ n : ℤ, y = (n:ℝ)/1024) ∧ |x-y| < 1/2048

theorem lattice (x y : ℝ) (h : nearest16 x y) (m : ℤ) (hm : (m:ℝ)/1024 ≠ y) :
    |x-y| < |x-(m:ℝ)/1024| := by
  obtain ⟨_,_,_,⟨n,rfl⟩,ht⟩ := h
  have he : m ≠ n := by intro ee; simp [ee] at hm
  have he' : |(m:ℝ)/1024-(n:ℝ)/1024| ≥ 1/1024 := by
    rcases lt_or_gt_of_ne he with hmn|hnm
    · have hl : (m:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hmn
      linarith only [neg_le_abs ((m:ℝ)/1024-(n:ℝ)/1024),hl]
    have hl : (n:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hnm
    linarith only [le_abs_self ((m:ℝ)/1024-(n:ℝ)/1024),hl]
  have hf := abs_sub_le ((m:ℝ)/1024) x ((n:ℝ)/1024)
  rw [abs_sub_comm ((m:ℝ)/1024) x] at hf
  linarith only [ht,hf,he']

theorem faithful (x y : ℝ) (h : nearest16 x y) (z : ℝ) (hz : candidates z)
    (hne : z ≠ y) : |x-y| < |x-z| := by
  have hl := h.1
  have ht := h.2.2.1
  rcases hz with lo | hi | ⟨m,rfl⟩
  · have hb : |x-y| ≤ |x-1| := by
      by_cases hy : 1 = y
      · rw [hy]
      have hu := lattice x y h 1024 (by norm_num;exact hy)
      norm_num at hu
      exact hu.le
    rw [abs_of_nonneg (by linarith : 0 ≤ x-1)] at hb
    linarith only [hb,lo,le_abs_self (x-z)]
  · have hu := lattice x y h 2048 (by norm_num;exact ne_of_gt ht)
    norm_num at hu
    have hs : x < 2 := by
      by_contra! hge
      rw [abs_of_nonneg (by linarith : 0 ≤ x-2)] at hu
      linarith only [hu,ht,le_abs_self (x-y)]
    rw [abs_of_neg (by linarith : x-2 < 0)] at hu
    linarith only [hu,hi,neg_le_abs (x-z)]
  exact lattice x y h m hne

def faithful_store (w e y : ℝ) :=
  let c := corrected square (input w) (pot w e)
  ∀ i, nearest16 (c i) y ∧ ∀ z, candidates z → z ≠ y → |c i-y| < |c i-z|

theorem store (w e y : ℝ) (n : ℤ) (hy : y = (n:ℝ)/1024)
    (hlo : 1 ≤ y) (hhi : y < 2)
    (hw : |e| ≤ w) (hb : |1+w-y| + |e| < 1/2048) :
    faithful_store w e y := by
  dsimp only [faithful_store]
  rw [changed]
  intro i
  have hu := abs_le.mp hw
  have hv := abs_le.mp (le_refl |1+w-y|)
  have he := abs_le.mp (le_refl |e|)
  have hf : nearest16 (![1+w+e,1+w,1+w,1+w-e] i) y := by
    refine ⟨?_,hlo,hhi,⟨n,hy⟩,abs_lt.mpr ⟨?_,?_⟩⟩ <;>
      fin_cases i <;> simp <;> linarith
  exact ⟨hf,faithful _ _ hf⟩

theorem rounds_down (e : ℝ) (he : |e| ≤ 1/16384) :
    faithful_store (1/4096) e 1 ∧ B square (flat 1) = 0 ∧
    pressureSq square (input (1/4096)) (pot (1/4096) e) = 2*e^2 ∧
    kinetic square (input (1/4096)) (flat 1) < 0 ∧
    0 < distanceSq square (input (1/4096)) (flat 1) := by
  obtain ⟨ha,hb,hc⟩ := numbers (1/4096) e 1
  refine ⟨store _ _ _ 1024 (by norm_num) le_rfl (by norm_num)
    (by linarith) (by norm_num; rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4096)]; linarith),
    loop_closed _,ha,?_⟩
  rw [hb,hc]
  norm_num

theorem rounds_up (e : ℝ) (he : |e| ≤ 1/16384) :
    faithful_store (3/4096) e (1025/1024) ∧ B square (flat (1025/1024)) = 0 ∧
    pressureSq square (input (3/4096)) (pot (3/4096) e) = 2*e^2 ∧
    0 < kinetic square (input (3/4096)) (flat (1025/1024)) ∧
    0 < distanceSq square (input (3/4096)) (flat (1025/1024)) := by
  obtain ⟨ha,hb,hc⟩ := numbers (3/4096) e (1025/1024)
  refine ⟨store _ _ _ 1025 (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by norm_num; rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4096)]; linarith),
    loop_closed _,ha,?_⟩
  rw [hb,hc]
  norm_num

end Kasumi.WallLedger.Cycle

#print axioms Kasumi.WallLedger.Cycle.loop_closed
#print axioms Kasumi.WallLedger.Cycle.changed
#print axioms Kasumi.WallLedger.Cycle.ideal
#print axioms Kasumi.WallLedger.Cycle.numbers
#print axioms Kasumi.WallLedger.Cycle.lattice
#print axioms Kasumi.WallLedger.Cycle.faithful
#print axioms Kasumi.WallLedger.Cycle.store
#print axioms Kasumi.WallLedger.Cycle.rounds_down
#print axioms Kasumi.WallLedger.Cycle.rounds_up
