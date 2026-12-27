import BuriedWeakEulerian

noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

open MeasureTheory
variable (P : Setup) (T : Train a) (ξ : ℝ)

def onSample (t z : ℝ) (s : Sample) := value P.D P.b z s.field t s.localX
def outside (t z : ℝ) := state (thin_pos t) zero_lt_one P.D (P.b z) (amp t)

theorem boundary_sample {n : ℕ} (F : Fin n → ℝ → Sample) (t z : ℝ)
    (edge : ∀ k, onSample P t z (F k (boundary ξ P.D t (k.val+1))) = outside P t z)
    (k : ℕ) (hk : k ≤ n) :
    onSample P t z (assemble ξ P.D t n F (boundary ξ P.D t k)) = outside P t z := by
  induction n with
  | zero => exact exterior P.D P.b z (-1) t
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hk with h|h
    · subst k
      have hh : ¬boundary ξ P.D t (n+1) ≤ boundary ξ P.D t n := by
        rw [next_boundary]
        linarith
      rw [assemble,if_neg hh]
      exact edge (Fin.last n)
    have hh := Nat.le_of_lt_succ h
    rw [assemble,if_pos (boundary_order ξ n k hh P.D t)]
    exact ih _ (fun k => edge k.castSucc) hh

theorem right_boundary (h : Admits a p) (ht : t ∈ times a) (c z : ℝ) :
    onSample P t z (cellAt P h c t (c+P.D*t+2)) = outside P t z := by
  have ho : outer t < 2 := (ordered h ht).2.2.2
  have hh : ¬c+P.D*t+2 ≤ c+P.D*t := by linarith
  simp only [cellAt,if_neg hh,sideAt,add_sub_cancel_left,one_mul,active,
    if_neg (not_le.mpr ho),onSample,outside]
  simpa only [one_mul] using exterior P.D P.b z 1 t

theorem state_boundary (ht : t ∈ times a) (z : ℝ) (k : ℕ) (hk : k ≤ T.points.length) :
    stateAt P T ξ t (boundary ξ P.D t k) z = outside P t z := by
  apply boundary_sample P ξ (fun k : Index T => cellAt P (ok T k) (site ξ k.val) t) t z _ k hk
  intro j
  rw [←edge_right]
  exact right_boundary P (ok T j) ht _ z

theorem start_state (ht : t ∈ times a) (z : ℝ) :
    stateAt P T ξ t (ξ+P.D*t) z = outside P t z := by
  simpa only [first_boundary] using state_boundary P T ξ ht z 0 (Nat.zero_le _)

theorem finish_state (ht : t ∈ times a) (z : ℝ) :
    stateAt P T ξ t (finish T ξ+P.D*t) z = outside P t z :=
  state_boundary P T ξ ht z _ le_rfl

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.boundary_sample
#print axioms Kasumi.BuriedWeak.right_boundary
#print axioms Kasumi.BuriedWeak.state_boundary
#print axioms Kasumi.BuriedWeak.start_state
#print axioms Kasumi.BuriedWeak.finish_state
