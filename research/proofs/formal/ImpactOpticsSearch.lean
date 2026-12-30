import ImpactOpticsRational

/-! A total search on rational widths. Equality at the algebraic endpoint is correctly rejected before any dyadic trials are considered. -/
noncomputable section
namespace Kasumi.Impact.Port.Optics
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder LensExact
open Design (Grid)

variable {p T h ε R : ℝ} {m n j : ℕ} {x y : Heat}

open Filter
open scoped Topology


theorem strict (hn : Fits n) (hs : safeRows (sequence n) R) : 2/contrast < R := by
  let c : Atlas.Rim.Arc := ⟨1,1,one_pos,one_pos⟩
  let y := lensDesign c (optics hn one_pos) (dragMode 1)
  obtain ⟨j,_,hm⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|) Finset.univ_nonempty
  have hh : |y j| < 1*contrast/2 := strict_drag c one_pos (admissible hn one_pos j)
  have he : applyRow (sequence n 1) 1 y = 1 := by
    rw [sequence,←same_row _ _ 1 _ (by decide)]
    exact congrFun (inverse hn one_pos c (dragMode 1)) 1
  have hu := row_size one_pos (hs.1 1) (fun i => hm i (Finset.mem_univ _))
  rw [he,div_one,abs_one] at hu
  have hpos := pos_of_mul_pos_left (one_pos.trans_le hu) (abs_nonneg _)
  rw [div_lt_iff₀ contrast_range.1]
  linarith only [hu.trans_lt (mul_lt_mul_of_pos_left hh hpos)]

theorem arbitrarily_near (R : ℚ) (hR : 2/contrast < (R:ℝ)) :
    ∀ᶠ n in atTop, passes n R := by
  filter_upwards [eventually_fits,eventually_safe hR] with n hn hs
  exact (pass_iff n R).mpr ⟨hn,hs⟩

theorem success (w : ℚ) : LensExact.accepted w ↔ ∃ n, passes n (w+2) := by
  rw [permission,sub_lt_iff_lt_add]
  have eq : ((w+2:ℚ):ℝ) = (w:ℝ)+2 := by push_cast; rfl
  rw [←eq]
  constructor
  · exact fun h => (arbitrarily_near _ h).exists
  rintro ⟨n,hn⟩
  obtain ⟨hl,hs⟩ := (pass_iff _ _).mp hn
  exact strict hl hs

def search (w : ℚ) : Option ℕ :=
  if h : LensExact.accepted w then some (Nat.find ((success _).mp h)) else none

theorem reject (w : ℚ) : search w = none ↔ (w:ℝ) ≤ 2/contrast-2 := by
  rw [←not_lt,←permission]
  unfold search
  split <;> simp_all

theorem first_valid (w : ℚ) (n : ℕ) :
    search w = some n ↔ passes n (w+2) ∧ ∀ j < n, ¬ passes j (w+2) := by
  unfold search
  split
  · rw [Option.some.injEq,Nat.find_eq_iff]
  next h =>
    rw [success] at h
    exact iff_of_false (by simp) (fun a => h ⟨n,a.1⟩)

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.strict
#print axioms Kasumi.Impact.Port.Optics.arbitrarily_near
#print axioms Kasumi.Impact.Port.Optics.success
#print axioms Kasumi.Impact.Port.Optics.reject
#print axioms Kasumi.Impact.Port.Optics.first_valid
