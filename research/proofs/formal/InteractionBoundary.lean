import InteractionEulerian

noncomputable section
namespace Kasumi.Interaction
open Set
open Fan
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
open BuriedWeak
attribute [local simp] SlipShock.final_coord

open Buried (inward wave Material Train)
open EulerRay (Axis Rates)
open StiffPhase (EOS)
variable {a : Range} {p t x : ℝ} {w : Fan.Field}

open MeasureTheory
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ)

def onSample (t z : ℝ) (s : Sample) := value P.D P.B z s.field t s.localX
def outside (t z r : ℝ) := value P.D P.B z (outerLayer r) t (r*2)

def exteriorSide (k : ℕ) : ℝ := if k=0 then -1 else 1

theorem boundary_sample {n : ℕ} (F : Fin n → ℝ → Sample) (t z : ℝ)
    (edge : ∀ k, onSample P t z (F k (boundary ξ P.D t (k.val+1))) = outside P t z 1)
    (k : ℕ) (hk : k ≤ n) :
    onSample P t z (assemble ξ P.D t n F (boundary ξ P.D t k)) = outside P t z (exteriorSide k) := by
  induction n with
  | zero =>
    have hk' : k=0 := Nat.eq_zero_of_le_zero hk
    subst k
    rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hk with h|h
    · subst k
      have hh : ¬boundary ξ P.D t (n+1) ≤ boundary ξ P.D t n := by
        rw [next_boundary]
        linarith
      rw [assemble,if_neg hh,exteriorSide,if_neg (Nat.succ_ne_zero n)]
      exact edge (Fin.last n)
    have hh := Nat.le_of_lt_succ h
    rw [assemble,if_pos (boundary_order ξ n k hh P.D t)]
    exact ih _ (fun k => edge k.castSucc) hh

theorem right_boundary (h : Admits a p) (ht : t ∈ times a) (c z : ℝ) :
    onSample P t z (cellAt P h c t (c+P.D*t+2)) = outside P t z 1 := by
  have ho : outer t < 2 := (ordered h ht).2.2.2
  have hh : ¬c+P.D*t+2 ≤ c+P.D*t := by linarith
  simp only [cellAt,if_neg hh,sideAt,add_sub_cancel_left,one_mul,active,
    if_neg (not_le.mpr ho),onSample,outside]


theorem state_boundary (ht : t ∈ times a) (z : ℝ) (k : ℕ) (hk : k ≤ T.points.length) :
    stateAt P T ξ t (boundary ξ P.D t k) z = outside P t z (exteriorSide k) := by
  apply boundary_sample P ξ (fun k : Index T => cellAt P (ok T k) (site ξ k.val) t) t z _ k hk
  intro j
  rw [←edge_right]
  exact right_boundary P (ok T j) ht _ z

theorem start_state (ht : t ∈ times a) (z : ℝ) :
    stateAt P T ξ t (ξ+P.D*t) z = outside P t z (-1) := by
  simpa only [first_boundary] using state_boundary P T ξ ht z 0 (Nat.zero_le _)

theorem finish_state (ht : t ∈ times a) (z : ℝ) :
    stateAt P T ξ t (finish T ξ+P.D*t) z = outside P t z (exteriorSide T.points.length) :=
  state_boundary P T ξ ht z _ le_rfl

theorem boundary_flux (ht : t ∈ times a) (z : ℝ) (k : ℕ) (hk : k ≤ T.points.length)
    (i : I) (m : Kind) :
    stream (ray P.D) (g P.L P.hL i) (stateAt P T ξ t (boundary ξ P.D t k) z i) m =
    stream (ray P.D) (g P.L P.hL i) (outside P t z 1 i) m := by
  rw [state_boundary P T ξ ht z k hk]
  have hh := glue P.D P.B z (exteriorSide k) P.L P.hL t 1
  exact contact_transfer m (n:=ray P.D) (hh.front i).1 rfl

end Kasumi.Interaction
#print axioms Kasumi.Interaction.boundary_sample
#print axioms Kasumi.Interaction.right_boundary
#print axioms Kasumi.Interaction.state_boundary
#print axioms Kasumi.Interaction.start_state
#print axioms Kasumi.Interaction.finish_state
#print axioms Kasumi.Interaction.boundary_flux
