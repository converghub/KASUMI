import BuriedWeakSplit

/-! A single internal-energy current test recovers both shock contributions. A stated bound on scalar measurement error yields joint and individual heat and work bounds. -/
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

open MeasureTheory
variable (P : Setup) (T : Train a) (ξ : ℝ)

variable (k : Index T) (B : Rect) (r : ℝ) (t₀ t₁ : ℝ)

structure Accuracy (a : Range) (L : I → ℝ) (i : I) (p s ε : ℝ) : Prop where
  admitted : Admits a (recovered L i a s)
  pressure : |recovered L i a s - p| ≤ 2*ε/j i
  heat : |recoveredHeat L i a s - irreversible i p| ≤ heatGain a*ε
  work : |recoveredWork L i a s - reversible L i p| ≤ workGain a*ε
  joint : |recoveredHeat L i a s - irreversible i p| +
    |recoveredWork L i a s - reversible L i p| ≤ ε

theorem accuracy (L : I → ℝ) (i : I) (h : Admits a p) {s ε : ℝ}
    (he : |s-output L i p| ≤ ε) : Accuracy a L i p s ε := by
  have hq : Admits a (recovered L i a s) := project_in _ _
  have hj := SlipShock.j_pos i
  have hv := (output_error L i h s).trans he
  refine ⟨hq,(pressure_error L i h s).trans ?_,?_,?_,?_⟩
  · gcongr
  · rw [recoveredHeat,heat_distance h hq L]
    exact mul_le_mul (fraction_bounds h hq).1 hv (abs_nonneg _) (heat_gain a).1.le
  · rw [recoveredWork,work_distance h hq]
    exact mul_le_mul (fraction_bounds h hq).2 hv (abs_nonneg _) (work_gain a).1.le
  rw [recoveredHeat,recoveredWork,exact_distance h hq]
  exact hv

variable (hc : Continuous P.b)
include hc

variable {t₀ t₁} (hr : r^2=1) (ht : t₀ < t₁) (hj : Icc t₀ t₁ ⊆ times a) (hb : OpenRect B)
include hr ht hj

include hb

theorem inversion (i : I) :
    recovered P.L i a (signal P T ξ B r t₀ t₁ i .internal k.val) = T.points.get k := by
  rw [internal_signal P T ξ k B r hc hr ht hj hb,recover_exact P.L i (ok T k)]

theorem recover_heat_work (i : I) :
    let d := signal P T ξ B r t₀ t₁ i .internal k.val
    recoveredHeat P.L i a d = irreversible i (T.points.get k) ∧
      recoveredWork P.L i a d = reversible P.L i (T.points.get k) := by
  simp only [recoveredHeat,recoveredWork,inversion P T ξ k B r hc hr ht hj hb,and_self]

theorem noisy_inversion (i : I) {s ε : ℝ}
    (he : |s-signal P T ξ B r t₀ t₁ i .internal k.val| ≤ ε) :
    Accuracy a P.L i (T.points.get k) s ε := by
  rw [internal_signal P T ξ k B r hc hr ht hj hb] at he
  exact accuracy P.L i (ok T k) he

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.accuracy
#print axioms Kasumi.BuriedWeak.inversion
#print axioms Kasumi.BuriedWeak.recover_heat_work
#print axioms Kasumi.BuriedWeak.noisy_inversion
