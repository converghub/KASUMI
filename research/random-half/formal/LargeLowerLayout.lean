import LargeLowerAnchor

/-! Separable tapers. The vertical mean correction makes horizontal
drift independent of the row. Each kernel has its own anisotropy. -/
noncomputable section
namespace Kasumi.Grid.Large
open Finset

open Band Real
variable {J : Type} [Fintype J]
    {m h w p : ℕ} [NeZero h] [NeZero w] {d : ℝ}

structure Layout (J : Type) (m h w : ℕ) where
  X : J → ℕ → ℝ
  Y : ℕ → ℝ
  R : J → ℝ
  T : J → ℝ
  z : ℝ
  η : ℝ
  G : ℝ
  n : ℕ
  guide : J → Guide

namespace Layout
variable (L : Layout J m h w)

def amp (x : ℕ) := ∑ j, Window.point (L.X j) w x
def path (x : ℕ) := ∑ j, Window.primitive (L.X j) w x
def deviation (y : ℕ) := Window.primitive L.Y h y - L.η*y
def goal (p : ℕ) := 2*(m:ℝ)*L.η*drift h w p*L.path m

structure Valid : Prop where
  X0 : ∀ j, L.X j 0=0
  Y0 : L.Y 0=0
  Xn : ∀ j i, 0 ≤ L.X j i
  Yn : ∀ i, 0 ≤ L.Y i
  Xend : ∀ j, Window.height (L.X j) w m=0
  Yend : Window.height L.Y h (2*m)=0
  last : L.deviation (2*m)=0
  eta : 0 ≤ L.η
  vert : ∀ j, 0 ≤ L.T j
  hY : ∀ y ≤ 2*m, Window.point L.Y h y ≤ 1 ∧
    Window.height L.Y h y ≤ 1 ∧ |L.deviation y| ≤ L.G
  hX : ∀ x ≤ m, L.amp x ≤ 1 ∧
    L.η*L.z*L.path x + ∑ j, (L.guide j).limit (L.R j) L.n (L.X j) w x ≤ 1 ∧
    L.z*L.amp x*L.G + ∑ j, Window.point (L.X j) w x * L.T j ≤ 1

variable {L} (hl : L.Valid)
    (K : ∀ j, Kernel h w (L.R j) (L.T j) d) (A : Finset (Label h w))

def bill := ∑ j, ((K j).H.invoice A + (K j).V.invoice A)

theorem bill_nonneg : 0 ≤ bill K A :=
  sum_nonneg fun _ _ => add_nonneg (Wave.positive ..) (Wave.positive ..)

theorem bill_sum (p : ℕ) :
    mass univ p (bill K) ≤ (Fintype.card (Label h w)).choose p *
      (Fintype.card J * (h*w*4*((294/1000)*exp (-d)))) := by
  have hs := sum_le_sum (s:=univ) fun j _ =>
    add_le_add ((K j).H.sum p) ((K j).V.sum p)
  simp only [bill,mass]
  rw [sum_comm]
  simp only [sum_add_distrib]
  simp only [mass,sum_add_distrib] at hs
  refine hs.trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

theorem bill_each (hb : bill K A < 1) (j : J) :
    (K j).H.invoice A < 1 ∧ (K j).V.invoice A < 1 := by
  have h := lt_of_le_of_lt (single_le_sum (s:=univ)
    (f:=fun j => (K j).H.invoice A + (K j).V.invoice A)
    (fun _ _ => add_nonneg (Wave.positive ..) (Wave.positive ..)) (mem_univ j)) hb
  exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (Wave.positive ..)) h,
    lt_of_le_of_lt (le_add_of_nonneg_left (Wave.positive ..)) h⟩

def row (j : J) (y : ℕ) (x : Fin w) := (K j).H.atEdge A (y,x)
def col (j : J) (x : ℕ) (y : Fin h) := (K j).V.atEdge A (y,x)
def H (y x : ℕ) := L.η*drift h w A.card*L.path x + Window.point L.Y h y *
  ∑ j, Window.lift (L.X j) (row K A j y) x
def V (y x : ℕ) := drift h w A.card*L.amp x*L.deviation y +
  ∑ j, Window.point (L.X j) w x * Window.lift L.Y (col K A j x) y

variable (L) in
def obs (y x : ℕ) := Window.point L.Y h y * L.amp x * signs A (y,x)

omit [NeZero h] in
theorem path_step (x : ℕ) : L.path (x+1) - L.path x = L.amp x := by
  simp only [path,amp,← sum_sub_distrib,Window.primitive_diff]

omit [Fintype J] [NeZero w] in
theorem deviation_step (y : ℕ) :
    L.deviation (y+1)-L.deviation y = Window.point L.Y h y-L.η := by
  simp only [deviation,Nat.cast_add,Nat.cast_one]
  linarith only [Window.primitive_diff L.Y (w:=h) y]

theorem field_step (y x : ℕ) :
    H K A y (x+1) - H K A y x + (V K A (y+1) x - V K A y x) = L.obs A y x := by
  let b := Window.point L.Y h y
  let z := drift h w A.card
  let g := fun j => Window.point (L.X j) w x
  let u := fun j x => Window.lift (L.X j) (row K A j y) x
  let v := fun j y => Window.lift L.Y (col K A j x) y
  have hj (j : J) :
      b*(u j (x+1)-u j x) + g j*(v j (y+1)-v j y) =
        b*g j*(signs A (y,x) - z) := by
    unfold u v row col
    rw [Window.lift_diff _ _ ((K j).row A y),Window.lift_diff _ _ ((K j).col A x),
      ← (K j).divergence A y x]
    unfold g b
    ring
  have he := sum_congr (s₁:=univ) rfl (fun j _ => hj j)
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,← sum_mul,← mul_sum] at he
  change b*((∑ j, u j (x+1)) - ∑ j, u j x) + _ =
    b*L.amp x*(signs A (y,x)-z) at he
  have hh : L.path (x+1) = L.amp x+L.path x := sub_eq_iff_eq_add.mp (path_step x)
  have hv : L.deviation (y+1) = b-L.η+L.deviation y :=
    sub_eq_iff_eq_add.mp (deviation_step y)
  simp only [mul_sub,sum_sub_distrib] at he
  change L.η*z*L.path (x+1)+b*(∑ j, u j (x+1)) -
      (L.η*z*L.path x + b*(∑ j, u j x)) +
      (z*L.amp x*L.deviation (y+1) + (∑ j, g j*v j (y+1)) -
        (z*L.amp x*L.deviation y + ∑ j, g j*v j y)) = b*L.amp x*signs A (y,x)
  rw [hh,hv]
  linarith only [he]

end Layout

end Kasumi.Grid.Large
#print axioms Kasumi.Grid.Large.Layout.field_step
#print axioms Kasumi.Grid.Large.Layout.bill_sum
