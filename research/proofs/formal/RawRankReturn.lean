import RawRankCorners

/-! Exact rational minimax price and midpoint when the endpoint checks succeed. The independent solver tolerance still applies. -/
namespace Kasumi.RawRank
open Buried Buried.Hermite PressureScan Condition
variable {a : Buried.Range} {o : PressureScan.Data} {A : Train a} {x y z q : ℝ}
variable {U V : List ℝ} {m n i : ℕ} {w : ℚ}
open BuriedFV
variable {B : List Span} {rs : List Cut} {r : Summary} {grid : List ℚ} {η R : ℚ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {J : Span} {S : List Band}

def endHeat (o : PressureScan.Data) (J : Span) := (heatQ o J.2,heatQ o J.1)

def emit (o : PressureScan.Data) (J : Span) (grid : List ℚ) (η : ℚ) : Summary :=
  let E := endHeat o J
  let q := course o grid
  let r := report q (qDepth q η) (Kasumi.Cut.mid E) (grossQ o)
  ⟨⟨true,0,(J.1,J.1)⟩,0,J,E,rad E,r,max (rad E) r.solverRadius⟩

structure Endpoint (o : PressureScan.Data) (S : List Band) (J : Span) (grid : List ℚ)
    (η : ℚ) (a : Buried.Range) : Prop where
  base : Basis o a
  ends : Extremes o S J.1 J.2
  positive : 0<η
  time : (qSteps (course o grid)).sum=(o.t:ℝ)
  integrator : Certified (course o grid) a η (Kasumi.Cut.mid (endHeat o J)) (grossQ o)
    (emit o J grid η).solution

theorem endpoint (hw : ready o grid η=true) (hv : validate o J=true) :
    ∃ a, Endpoint o [spanBand J] J grid η a := by
  obtain ⟨h₁,hn,h₂,_,_,he,ht,h₀⟩ := of_decide_eq_true hw
  let a := asRange (course o grid) h₁
  have ha : On o a := ⟨rfl,rfl⟩
  refine ⟨a,⟨ha,hn,by exact_mod_cast h₂,by simp [realRow,h₀]⟩,validated hv,he,?_,report_verified h₁ he⟩
  rw [←qSteps_sum]
  exact congrArg Rat.cast ht

variable (h : Endpoint o S J grid η a)
include h

theorem returned_radius :
    ((emit o J grid η).heatRadius:ℝ)=risk o a o.t J.1 J.2 := by
  change (rad (endHeat o J):ℝ)=_
  simp [endHeat,rad,heat_cast o h.base.model,risk,valueAt]

theorem computed_price (K : ℝ) :
    Attain D g y₀ α L hL (Conforms (a:=a) D g y₀ α o S)
        (qSteps (course o grid)) K ↔ ((emit o J grid η).heatRadius:ℝ)≤K := by
  rw [nonlinear_optimal D g y₀ α L hL h.base h.ends h.integrator.schedule,h.time,returned_radius h]

theorem observed_heat (ha : Conforms D g y₀ α o S A) :
    |readShock D g y₀ α L hL A o.t-↑(Kasumi.Cut.mid (endHeat o J))| ≤
      ((emit o J grid η).heatRadius:ℝ) := by
  have ht := allowed_time h.integrator.schedule
  rw [h.time] at ht
  have hh := physical_band D g y₀ α L hL h.base h.ends ht ha
  rw [returned_radius h,risk,endHeat,Kasumi.Cut.mid,abs_le]
  simp only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,heat_cast o h.base.model]
  unfold valueAt at hh ⊢
  constructor <;> linarith only [hh.1,hh.2]

end Kasumi.RawRank
#print axioms Kasumi.RawRank.endpoint
#print axioms Kasumi.RawRank.returned_radius
#print axioms Kasumi.RawRank.computed_price
#print axioms Kasumi.RawRank.observed_heat
