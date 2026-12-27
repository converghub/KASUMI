import BuriedWeakTwoPoint

/-! The first tile in the two matching histories gives distinct weak internal-energy measurements. This uses the known spatial origin of the train. -/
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

variable {d x : ℝ} {n : ℕ} (P : Setup) (K : Fits a d n x)
    (ξ : ℝ) (B : Rect) (r t₀ t₁ : ℝ) (i : I) (z : ℝ)

def twinHistory (e : Bool) := history P.D P.b z P.α P.L P.hL (train K e) n
def twinMeasurement (e : Bool) := signal P (train K e) ξ B r t₀ t₁ i .internal 0
def twinHeat (t : ℝ) (e : Bool) := readShock P.D P.b z P.α P.L P.hL (train K e) t

theorem tile_head (d x : ℝ) (n : ℕ) (e : Bool) :
    ∃ rest, tiles d n e x = (if e then x+d else x)::rest := by
  induction n with
  | zero => cases e <;> exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨tail,he⟩ := ih
    exact ⟨tail ++ tiles d n (!e) (x+d),by rw [tiles,he,List.cons_append]⟩

theorem head_position (e : Bool) :
    ∃ k : Index (train K e), k.val=0 ∧ (train K e).points.get k = if e then x+d else x := by
  obtain ⟨tail,he⟩ := tile_head d x n e
  have hT : (train K e).points = (if e then x+d else x)::tail := he
  refine ⟨⟨0,by rw [hT]; simp⟩,rfl,?_⟩
  rw [List.get_eq_getElem]
  simp [hT]

variable {t₀ t₁} (hc : Continuous P.b) (hr : r^2=1) (ht : t₀ < t₁)
    (hj : Icc t₀ t₁ ⊆ times a) (hb : OpenRect B)
include hc hr ht hj hb

theorem first_signal (e : Bool) :
    twinMeasurement P K ξ B r t₀ t₁ i e = output P.L i (if e then x+d else x) := by
  obtain ⟨k,hk,hp⟩ := head_position K e
  unfold twinMeasurement
  rw [←hk,internal_signal P (train K e) ξ k B r hc hr ht hj hb,hp]

theorem probe_gap :
    twinMeasurement P K ξ B r t₀ t₁ i true - twinMeasurement P K ξ B r t₀ t₁ i false =
      j i*d/2 := by
  rw [first_signal P K ξ B r i hc hr ht hj hb,first_signal P K ξ B r i hc hr ht hj hb]
  simp [output]
  ring

theorem beyond_history (hn : 1 ≤ n) :
    twinHistory P K z false = twinHistory P K z true ∧
    twinMeasurement P K ξ B r t₀ t₁ i false < twinMeasurement P K ξ B r t₀ t₁ i true := by
  refine ⟨same_history P.D P.b z P.α P.L P.hL K hn,sub_pos.mp ?_⟩
  rw [probe_gap P K ξ B r i hc hr ht hj hb]
  exact half_pos (mul_pos (SlipShock.j_pos i) K.pos)

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.tile_head
#print axioms Kasumi.BuriedWeak.head_position
#print axioms Kasumi.BuriedWeak.first_signal
#print axioms Kasumi.BuriedWeak.probe_gap
#print axioms Kasumi.BuriedWeak.beyond_history
