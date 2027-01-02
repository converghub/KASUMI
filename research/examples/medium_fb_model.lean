import medium_fb_geo
import medium_fb_shell
import medium_extend

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus.Feedback
open Set Filter Driven
open scoped Topology NNReal

/-! There are n moving interior nodes plus the gas-liquid wall.
All energies and volumes are per radian per unit axial length. -/

abbrev Row (n : ℕ) := Fin (n+1) → ℝ
abbrev Phase (n : ℕ) := ℝ × Row n × Row n × Row n

structure Model (n : ℕ) where
  d : LoadModel
  good : ShellPositive d
  ref : 0 < d.b
  m : Row n
  interior : ∀ i, i ≠ Fin.last n → 0 < m i
  wall : m (Fin.last n) = 0
  κ : Row n
  bulk : ∀ i, 0 ≤ κ i
  p : ℝ → ℝ
  regular : ContDiff ℝ 1 p

variable {n : ℕ}

def Q (z : Phase n) := z.2.1
def H (z : Phase n) := z.2.2.1
def K (z : Phase n) := z.2.2.2
def V (z : Phase n) (i : Fin (n+1)) := jump (Q z) i / 2
def D (z : Phase n) := jump (H z)
def admissible (n : ℕ) : Set (Phase n) :=
  {z | ∀ i, 0 < V z i ∧ 0 < K z i}

def therm (z : Phase n) (i : Fin (n+1)) := K z i / V z i ^ 2
def internal (z : Phase n) (i : Fin (n+1)) := K z i / V z i
def inside (z : Phase n) := ∑ i, internal z i
def q (z : Phase n) := Q z (Fin.last n)
def h (z : Phase n) := H z (Fin.last n)

variable (S : Model n)

def pressure (z : Phase n) (i : Fin (n+1)) :=
  therm z i - S.κ i * D z i / V z i

def accel (z : Phase n) (i : Fin (n+1)) :=
  if i = Fin.last n then
    (pressure S z (Fin.last n) - S.p z.1 - resistance S.d (q z) (h z)) / loadMass S.d (q z)
  else
    H z i ^ 2 / Q z i + Q z i / S.m i * force (pressure S z) i

def flow (z : Phase n) : Phase n :=
  (1,fun i => 2 * H z i,accel S z,fun i => S.κ i * D z i ^ 2)

def kinetic (z : Phase n) (i : Fin (n+1)) := S.m i * H z i ^ 2 / (2 * Q z i)
def energy (z : Phase n) := inside z + (∑ i, kinetic S z i) + shellStore S.d (q z) (h z)
def loss (z : Phase n) :=
  shellDrag S.d (q z) (h z) + shellLiquid S.d (q z) (h z) + shellSolid S.d (q z) (h z)
def heatBulk (z : Phase n) := ∑ i, S.κ i * D z i ^ 2 / V z i
def compression (z : Phase n) := -(∑ i, therm z i * D z i)

theorem m_nonneg (i : Fin (n+1)) : 0 ≤ S.m i := by
  by_cases e : i = Fin.last n
  · rw [e,S.wall]
  exact (S.interior i e).le

variable {z : Phase n}

theorem jumps (hz : z ∈ admissible n) (i : Fin (n+1)) : 0 < jump (Q z) i := by
  have hv := (hz i).1
  unfold V at hv
  linarith

theorem q_pos (hz : z ∈ admissible n) (i : Fin (n+1)) : 0 < Q z i :=
  (jumps hz i).trans_le (jump_bounds (jumps hz) i).1

theorem wall_balance (hz : z ∈ admissible n) :
    loadMass S.d (q z) * accel S z (Fin.last n) + resistance S.d (q z) (h z) =
      pressure S z (Fin.last n) - S.p z.1 := by
  rw [accel,if_pos rfl,mul_div_cancel₀ _ (S.good.mass (show 0 < q z from q_pos hz _)).ne',
    sub_add_cancel]

theorem stresses (hz : z ∈ admissible n) :
    ∃ T U, LoadBalance S.d (q z) (h z) (accel S z (Fin.last n))
      (pressure S z (Fin.last n)) (pressure S z (Fin.last n) - S.p z.1) T U :=
  (load_reduction S.good.hL S.good.hA (q_pos hz (Fin.last n)) _ _ _ _).mpr
    (wall_balance S hz).symm

end Kasumi.FreeBoundary.Medium.Annulus.Feedback
end
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.m_nonneg
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.jumps
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.q_pos
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.wall_balance
#print axioms Kasumi.FreeBoundary.Medium.Annulus.Feedback.stresses
