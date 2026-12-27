import BuriedWeakTotalMinimax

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

variable (P : Setup) (i : I) (t : ℝ) {n : ℕ}

theorem scalar_mono {q : ℝ} (hp : Admits a p) (hq : Admits a q) (hle : p ≤ q) :
    irreversible i p ≤ irreversible i q ∧
    reversible P.L i p ≤ reversible P.L i q := by
  have ho := sub_nonneg.mpr ((output_strict P.L i).monotone hle)
  have hc := fraction_between (strong hp) (strong hq)
  rw [←sub_nonneg,←sub_nonneg (b:=reversible P.L i p),
    heat_secant hp hq P.L,work_secant hp hq]
  exact ⟨mul_nonneg (sub_nonneg.mpr hc.2.le) ho,mul_nonneg hc.1.le ho⟩

theorem totals_mono (ht : 0 ≤ t) {p q : Fin n → ℝ}
    (h : ∀ k, Admits a (p k) ∧ Admits a (q k) ∧ p k ≤ q k) :
    trueHeat t p ≤ trueHeat t q ∧ trueWork t p ≤ trueWork t q := by
  let L : I → ℝ := fun _ => 0
  let P₀ : Setup := ⟨0,fun _ => 0,0,L,fun _ => le_rfl⟩
  have he := fun k => scalar_mono P₀ 0 (h k).1 (h k).2.1 (h k).2.2
  rw [←scale_heat 0 t,←scale_heat 0 t,←scale_work P₀ 0 t,←scale_work P₀ 0 t]
  exact ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => (he k).1)
    (multiplier_nonneg 0 t ht),
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
      by linarith only [(he k).2]) (multiplier_nonneg 0 t ht)⟩

structure ExactRange {α : Type*} (S : α → Prop) (F : α → ℝ) (u v : α) : Prop where
  low : S u
  high : S v
  inside : ∀ p, S p → F u ≤ F p ∧ F p ≤ F v

variable {α : Type*} {S : α → Prop} {F : α → ℝ} {u v : α}
    (h : ExactRange S F u v)
include h

theorem midpoint_error {z : α} (hz : S z) :
    |(F u+F v)/2-F z| ≤ (F v-F u)/2 := by
  have he := h.inside z hz
  rw [abs_le]
  constructor <;> linarith

theorem midpoint_minimax : IsLeast {R : ℝ | ∃ H : ℝ, ∀ p, S p → |H-F p| ≤ R}
    ((F v-F u)/2) := by
  refine ⟨⟨_,fun _ hp => midpoint_error h hp⟩,?_⟩
  rintro R ⟨H,hR⟩
  have hlo := (le_abs_self _).trans (hR u h.low)
  have hhi := (neg_le_abs _).trans (hR v h.high)
  linarith

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.scalar_mono
#print axioms Kasumi.BuriedWeak.totals_mono
#print axioms Kasumi.BuriedWeak.midpoint_error
#print axioms Kasumi.BuriedWeak.midpoint_minimax
