import DeepFloorMargin

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band
variable {D : Plan} {Q : Bool → ℝ} {d e : ℝ}
variable (K : Fleet D d) (A : Finset Place) (J : Adjusted K A Q)
variable (v : D.Valid Q) (S : ∀ j, Survey (K j).H (D.guide j) D.n e)
  (hb : ∀ j, (K j).H.invoice A < 1)
  (hs : ∀ j, Markers.cost (S j) A < 1)
  (hz : |drift 128 80 A.card| ≤ D.z)

def rowFlux (y x : ℕ) := smoothH K A J y (min x (2*512-x))
def colFlux (y x : ℕ) := if x < 512 then smoothV K A J y x else -smoothV K A J y (2*512-1-x)

include v
theorem observation {y x : ℕ} (hy : y < 1024) (hx : x < 512) :
    |D.obs A y x| ≤ 1 := by
  rw [Plan.obs,abs_mul,abs_mul,abs_of_nonneg (ypos y),abs_of_nonneg (amp_pos v hx)]
  have hn : |signs A ((y:Fin 128),(x:Fin 80))| = 1 := by unfold signs; split <;> simp
  rw [hn,mul_one]
  exact mul_le_one₀ (band y hy.le).1 (amp_pos v hx) (v.scan x hx.le).small

include J hb hs hz in
theorem eligible : Input (unitGrid (2*512) (2*512)) (D.reports A) := by
  have hu (y : ℕ) (_ : y < 2*512) :
      rowFlux K A J y 0 = 0 ∧ rowFlux K A J y (2*512) = 0 := by
    simp [rowFlux,west K A J v]
  have hv (x : ℕ) (_ : x < 2*512) :
      colFlux K A J 0 x = 0 ∧ colFlux K A J (2*512) x = 0 := by
    simp [colFlux,(ends K A J _).1,(ends K A J _).2]
  refine ⟨⟨Cone.field (rowFlux K A J) (colFlux K A J),?_,?_⟩,?_⟩
  · rintro (⟨y,x⟩|⟨y,x⟩)
    · exact capH K A J v S hb hs hz y.isLt
        (show min (x.val+1) (2*512-(x.val+1)) ≤ 512 by omega)
    change |colFlux K A J (y.val+1) x.val| ≤ 1
    unfold colFlux
    split
    · exact capV K A J v hz y.isLt (by omega)
    rw [abs_neg]
    exact capV K A J v hz y.isLt (by omega)
  · funext i
    rw [Cone.field_div _ _ hu hv]
    simp only [rowFlux,colFlux,Plan.reports,mirror,halfMap]
    by_cases h : i.2.val < 512
    · rw [min_eq_left (show i.2.val+1 ≤ 2*512-(i.2.val+1) by omega),
        min_eq_left (show i.2.val ≤ 2*512-i.2.val by omega),
        min_eq_left (show i.2.val ≤ 2*512-1-i.2.val by omega)]
      simp only [if_pos h,flow_step K A J v]
    have hi := i.2.isLt
    rw [min_eq_right (show 2*512-(i.2.val+1) ≤ i.2.val+1 by omega),
      min_eq_right (show 2*512-i.2.val ≤ i.2.val by omega),
      min_eq_right (show 2*512-1-i.2.val ≤ i.2.val by omega),
      show 2*512-(i.2.val+1) = 2*512-1-i.2.val by omega,
      show 2*512-i.2.val = 2*512-1-i.2.val+1 by omega]
    simp only [if_neg h,← flow_step K A J v]
    ring
  intro i
  have h := observation A v (halfMap i).1.isLt (halfMap i).2.isLt
  unfold Plan.reports mirror
  split
  · exact h
  rwa [abs_neg]



end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.eligible
