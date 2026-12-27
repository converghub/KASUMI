import InteractionEulerian
import InteractionTraces
import FanEulerian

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

/-! The extension used for differentiation changes no sampled state at
any laboratory point, including contacts, moving ends and the empty train. -/
variable (P : FlowData) (T : Buried.Train a) (ξ : ℝ)

def equivalent (t : ℝ) (w : Sample) (v : Fan.Sample) :=
  (∀ z, value P.D P.B z w.field t w.localX = value P.D P.B z v.1 t v.2) ∧
    w.field.base.ux t w.localX = v.1.base.ux t v.2

theorem active_equivalent (h : Admits a p) (r x : ℝ) (hx : 0 ≤ r*x) (ht : t ∈ times a) :
    equivalent P t ⟨active P h r t (r*x),x⟩ (branches h P.α r t (r*x),x) := by
  simp only [active,branches,Fan.splitAt,movingEdge,contact,BuriedWeak.shock]
  split_ifs
  · exact ⟨fun z => rear_same h P.D P.B z P.α r hx ht,rfl⟩
  · exact ⟨fun z => fore_same h P.D P.B z P.α r ht,rfl⟩
  · exact ⟨fun z => mid_same P.D P.B z P.α r ht,rfl⟩
  exact ⟨fun _ => rfl,rfl⟩

theorem cell_equivalent (h : Admits a p) (c X : ℝ) (ht : t ∈ times a) :
    equivalent P t (cellAt P h c t X) (tileSample h P.D P.α c t X) := by
  simp only [cellAt,tileSample]
  split
  · rename_i hx
    exact active_equivalent P h (-1) (X-(c+P.D*t)) (by linarith only [hx]) ht
  rename_i hx
  exact active_equivalent P h 1 (X-(c+P.D*t)) (by linarith only [hx]) ht

theorem coupled_selector {n : ℕ} (X : ℝ) (F : Fin n → ℝ → Sample) (G : Fin n → AtlasAt)
    (h : ∀ k, equivalent P t (F k X) (G k t X)) :
    equivalent P t (assemble ξ P.D t n F X) (labBuild P.D ξ n G t X) := by
  induction n with
  | zero =>
    simp only [assemble,labBuild,neg_one_mul]
    exact ⟨fun _ => rfl,rfl⟩
  | succ n ih =>
    rw [assemble,labBuild]
    split
    · exact ih _ _ fun k => h k.castSucc
    exact h (Fin.last n)

theorem exact_state (X z : ℝ) (ht : t ∈ times a) :
    stateAt P T ξ t X z = Fan.stateAt P.D P.B P.α T ξ t X z ∧
    gradientAt P T ξ t X = Fan.gradAt P.D P.α T ξ t X := by
  have h := coupled_selector P ξ X
    (fun k : Index T => cellAt P (ok T k) (site ξ k.val) t)
    (fun k : Index T => tileSample (ok T k) P.D P.α (site ξ k.val))
    (fun k => cell_equivalent P (ok T k) (site ξ k.val) X ht)
  exact ⟨h.1 z,congrArg (·+thin t) h.2⟩

end Kasumi.Interaction
#print axioms Kasumi.Interaction.active_equivalent
#print axioms Kasumi.Interaction.cell_equivalent
#print axioms Kasumi.Interaction.coupled_selector
#print axioms Kasumi.Interaction.exact_state
