import ConditionSplitRisk

/-! Exact six-component cost of returning a train that itself agrees with all observations. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

open Buried Buried.Hermite PressureScan BuriedFV
variable {a : Range} {o : PressureScan.Data} {S : List Band}
variable {x l u t K R c : ℝ} {A B : Train a} {H : List ℝ}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable (h : Basis o a) (he : Extremes o S l u) (w : Schedule a H)

def Physical (M : Train a → Prop) (H : List ℝ) (R : ℝ) :=
  ∃ B, M B ∧ ∀ A, M A → Within R (exactTerms D α L hL g y₀ A H) (exactTerms D α L hL g y₀ B H)

noncomputable def price (o : PressureScan.Data) (a : Range) (t l u x : ℝ) :=
  risk o a t l u+|valueAt o a t x-best o a t l u|

include h he w
theorem center_cost (hb : Conforms D g y₀ α o S B) (K : ℝ) :
    (∀ A : Train a, Conforms D g y₀ α o S A →
      Within K (exactTerms D α L hL g y₀ A H) (exactTerms D α L hL g y₀ B H)) ↔
      price o a H.sum l u (product B)≤K := by
  have ht := allowed_time w
  rw [price,valueAt,←(thermal D g y₀ α h.sample L hL ht h.length hb.1).1,
    ←nonlinear_price D g y₀ α L hL h he ht]
  rw [exact_direct D α L hL g y₀ B w,hb.1.1,gross_value D g y₀ α h.length h.sample hb.1]
  exact forall_congr' fun _ => forall_congr' fun hv =>
    joint_value D g y₀ α L hL h.length h.sample w hv.1 _ _

theorem feasible_cost (K : ℝ) :
    Physical D g y₀ α L hL (Conforms (a:=a) D g y₀ α o S) H K ↔
      ∃ x, Legal (matrices o) S (limitsQ o) x ∧ price o a H.sum l u x≤K := by
  constructor
  · rintro ⟨B,hb,hk⟩
    exact ⟨_,(conforms_iff D g y₀ α h S _).mpr ⟨B,hb,rfl⟩,
      (center_cost D g y₀ α L hL h he w hb K).mp hk⟩
  rintro ⟨x,hx,hk⟩
  obtain ⟨B,hb,rfl⟩ := (conforms_iff D g y₀ α h S _).mp hx
  exact ⟨B,hb,(center_cost D g y₀ α L hL h he w hb K).mpr hk⟩

theorem smaller_cost (R : ℝ) :
    (∃ K<R, Physical D g y₀ α L hL (Conforms (a:=a) D g y₀ α o S) H K) ↔
      ∃ x, Legal (matrices o) S (limitsQ o) x ∧ price o a H.sum l u x<R := by
  simp_rw [feasible_cost D g y₀ α L hL h he w]
  constructor
  · rintro ⟨K,hk,x,hx,hp⟩
    exact ⟨x,hx,hp.trans_lt hk⟩
  rintro ⟨x,hx,hp⟩
  exact ⟨_,hp,x,hx,le_rfl⟩

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.center_cost
#print axioms Kasumi.Condition.RealCenter.feasible_cost
#print axioms Kasumi.Condition.RealCenter.smaller_cost
