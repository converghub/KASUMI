import ImpactReleaseLawPhysical
import ImpactReleaseLawJoint

/-! Exterior and interior weak entropy balances for the entire box.
Equality of the two tests is imposed only on the internal lip. -/
noncomputable section
namespace Kasumi.Impact.Film.Release.Second
open Coupled Wedge MeasureTheory
open Kasumi.Impact.Film.Second (InteriorTest totalFront rightFlux leftFlux plateWall
  gasWall faceAt fronts)

variable (d : Setup) {S : Stack} (w : Window S) (φ : Bool → Scalar)

def testing := four (fun b i => tested d w b i (φ b))
def totalVolume := four (fun b i => volumeSource d w b i (φ b))
def totalJoint := both (fun i => interfaceProduction d w i φ)
def generated := totalVolume d w φ + totalFront w φ + totalJoint d w φ
def first := four (fun b i => (run d w b i).first (φ b))
def last := four (fun b i => (run d w b i).last (φ b))
def outside := four (fun b i => outflow d w b i (φ b))

variable (ho : S.Oriented) (hn : Expanding S) (ht : d.start ≤ w.start)
include ho hn ht

theorem balance (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ) :
    testing d w φ + generated d w φ = last d w φ - first d w φ + outside d w φ := by
  have eqn (b i : Bool) := strip_balance d w b i ho hn ht (hp b)
  simp only [testing,generated,totalVolume,totalFront,totalJoint,last,first,outside,four,both]
  linear_combination eqn false false + eqn false true + eqn true false + eqn true true -
    trace_sum d w false φ hc - trace_sum d w true φ hc

theorem no_boundary (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hs : InteriorTest w φ) :
    first d w φ = 0 ∧ last d w φ = 0 ∧ outside d w φ = 0 := by
  have h (b i : Bool) := run_law d w b i ho hn ht (hp b)
  have ha (b i : Bool) := (h b i).initial (hs.first b)
  have he (b i : Bool) := (h b i).terminal (hs.last b)
  have hz (b i : Bool) : outflow d w b i (φ b) = 0 := by
    rw [outflow,(h b i).sides (hs.clear b)]
    simp only [rightFlux,plateWall,faceAt,end_face _ _ _ _ (hs.east b),leftFlux,
      gasWall,Entropy.edge_zero (hs.west b),add_zero,sub_zero]
  simp only [first,last,outside,four,both,ha,he,hz,add_zero,and_self]

theorem interior_balance (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ)
    (hs : InteriorTest w φ) : testing d w φ + generated d w φ = 0 := by
  obtain ⟨ha,he,hf⟩ := no_boundary d w φ ho hn ht hp hs
  rw [balance d w φ ho hn ht hp hc,ha,he,hf,sub_zero,add_zero]

theorem unit_budget :
    last d w ones - first d w ones + outside d w ones = generated d w ones := by
  have e := balance d w ones ho hn ht (fun _ => contDiff_const) (fun _ => rfl)
  have hz : testing d w ones = 0 := by
    simp [testing,four,both,tested,work,ones,dx,show (1 : Scalar) = fun _ => 1 from rfl]
  rw [hz,zero_add] at e
  exact e.symm

end Kasumi.Impact.Film.Release.Second
#print axioms Kasumi.Impact.Film.Release.Second.balance
#print axioms Kasumi.Impact.Film.Release.Second.no_boundary
#print axioms Kasumi.Impact.Film.Release.Second.interior_balance
#print axioms Kasumi.Impact.Film.Release.Second.unit_budget
