import ImpactGridBox
import ImpactGridBoxDecisionCase
import ImpactGridBoxCost
import ImpactGridBoxMeshSharp

/-!
The adaptive threshold decision also supplies a working precision for
the six coefficients and the forward probe. Their common absolute
budget can be evaluated after the comparison, without a reference state.
-/
namespace Kasumi.Impact.Port.GridBox
open Bracket
open Design (Grid)
open Atlas.Cylinder (meshStep last_step)

variable {T : ℚ} {p : ℕ} {d : Grid}

theorem precision_min (i : ℕ) : 32 ≤ precision i :=
  le_trans (by decide : 32 ≤ 64)
    (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ (by decide)))

theorem certified_comparison (r : Request) (o : Reading) (q : ℚ) :
    let v := resolve r o q
    let p := precision v.stage
    let a := assemble p r.T r.grid r.positive
    let y := a.forward r.U r.C r.ν r.k
    let δ := gridScale r.T r.grid * roundoff p
    confirms r o q v = true ∧ Compares (reading r o) q v.order ∧
    prepare p r.T r.grid = some a ∧ Covers r.T r.grid a.factors ∧ Signed r.grid a.factors ∧
    Uniform δ a.factors ∧ Holds y (SurveyApp.forwardIncrements r.T r.U r.C r.ν r.k r.grid) ∧
    width y ≤ |r.U| * δ := by
  intro v p a y δ
  have hp : 32 ≤ p := precision_min _
  have ha : prepare p r.T r.grid = some a := by
    rw [prepare,dif_pos ⟨r.positive,r.bounded⟩]
  obtain ⟨hc,hs,_,_,hy⟩ := prepare_holds ha
  refine ⟨(confirms_iff _ _ _ _).mpr rfl,resolve_correct r o q,
    ha,hc,hs,?_,hy r.U r.C r.ν r.k,?_⟩
  · unfold a
    rw [assemble_factors p r.positive r.bounded]
    exact factor_control hp r.positive r.bounded r.grid
  unfold y a
  rw [assemble_forward]
  exact signal_control hp r.positive r.bounded _ _ _ _ _

end Kasumi.Impact.Port.GridBox
#print axioms Kasumi.Impact.Port.GridBox.precision_min
#print axioms Kasumi.Impact.Port.GridBox.certified_comparison
