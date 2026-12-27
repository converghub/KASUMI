import RealCenterPrice

/-! The minimum over realizable reports is attained, even for a disconnected product set. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

open Buried Buried.Hermite PressureScan BuriedFV
variable {a : Range} {o : PressureScan.Data} {S : List Band}
variable {x l u t K R c : ℝ} {A B : Train a} {H : List ℝ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable (h : Basis o a) (he : Extremes o S l u) (w : Schedule a H)

theorem attained (hl : 0<l) (he : Extremes o S l u) (a : Range) (t : ℝ) :
    ∃ x, Legal (matrices o) S (limitsQ o) x ∧
    ∀ y, Legal (matrices o) S (limitsQ o) y → price o a t l u x≤price o a t l u y := by
  let P := {x | Legal (matrices o) S (limitsQ o) x}
  have hc : IsCompact P :=
    isCompact_Icc.inter_right ((closed_system _).inter (closed_test _))
  have hd : ContinuousOn (price o a t l u) P := by
    unfold price valueAt Hermite.heat
    exact continuousOn_const.add ((ContinuousOn.sub
      (continuousOn_const.add (continuousOn_const.div continuousOn_id
        (fun _ hx => (hl.trans_le (between_extrema he hx).1).ne'))) continuousOn_const).abs)
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn ⟨l,he.lower.legal⟩ hd
  exact ⟨x,hx,fun _ hy => hm hy⟩

include h he w
theorem optimal_train :
    ∃ x, Legal (matrices o) S (limitsQ o) x ∧ ∀ K,
      Physical D g y₀ α L hL (Conforms (a:=a) D g y₀ α o S) H K ↔
      price o a H.sum l u x≤K := by
  obtain ⟨x,hx,hm⟩ := attained (broad_factor h he (allowed_time w).1).1 he a H.sum
  refine ⟨x,hx,fun K => ?_⟩
  rw [feasible_cost D g y₀ α L hL h he w]
  exact ⟨fun ⟨y,hy,hw⟩ => (hm y hy).trans hw,fun hk => ⟨x,hx,hk⟩⟩

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.attained
#print axioms Kasumi.Condition.RealCenter.optimal_train
