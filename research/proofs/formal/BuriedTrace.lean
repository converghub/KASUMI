import BuriedIrreversible
import BuriedContact

noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
open MovingPatch
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D : ℝ) (b : ℝ → ℝ) (y α r : ℝ) (hr : r^2=1)
    (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

def before := value D b y (inlet h α r) t (r*core a p t)
def after := value D b y (middle h α) t (r*core a p t)
def shared := b y+(middle h α).v t (r*core a p t)

theorem same_before (i : I) :
    before (t:=t) h D b y α r i = pre h D r (shared (t:=t) h b y α r) i := by
  rw [before,value,shear_match]
  simp only [inlet,quiet,pre,shared,sub_eq_add_neg]
theorem same_after (i : I) :
    after (t:=t) h D b y α r i = post h D (shared (t:=t) h b y α r) i := by
  rw [after,value]
  simp only [middle,quiet,post,shared,add_zero]

structure Through (G : I → StiffPhase.EOS) (n : V → ℝ) (z P : ℝ)
    (l q : I → State V) : Prop where
  front : ∀ i, FrontHeat.Admissible (G i) n z (l i) (q i)
  pressure : ∀ i, (l i).p < (q i).p
  mass : ∀ i, NormalTrace.j n z (l i) = j i*(P-1)
  entropy : ∀ i, FrontHeat.entropyFlux (G i) n z (l i) < FrontHeat.entropyFlux (G i) n z (q i)
  heat : ∀ i, FrontHeat.shockBoth (G i) n z (l i) (q i) = j i*rate P/2
  work : ∀ i, FrontHeat.revBoth (G i) n z (l i) (q i) = j i*(P+1)/2-(G i).pInf-j i*rate P/2

include hr in
theorem through (t : ℝ) : Through (g L hL) (inward r) (wave D r p) p
    (before (t:=t) h D b y α r) (after (t:=t) h D b y α r) := by
  constructor <;> intro i <;> simp only [same_before,same_after]
  · exact front_ok h D r _ hr L hL i
  · exact pressure_rise h D r _ i
  · exact arriving h D r _ hr i
  · exact sub_pos.mp ((FrontHeat.strict_iff (front_ok h D r _ hr L hL i)).2.mpr
      (pressure_rise h D r _ i))
  · exact heat_through h D r _ hr L hL i
  exact work_through h D r _ hr L hL i

end Kasumi.Buried
#print axioms Kasumi.Buried.same_before
#print axioms Kasumi.Buried.same_after
#print axioms Kasumi.Buried.through
