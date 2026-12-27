import ConditionRisk
import ConditionSearch

/-! Rational interval endpoint error and excess above the exact conditional price. The same three Hermite matrices suffice for every degree. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : Data} {P : List Device} {f : Device}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {l u t K : ℝ} {H : List ℝ}
variable (h : Basis o a) (he : LimitsOf o P l u)
variable (hp : Okay a P) (ht : (o.t:ℝ)∈Set.Icc 0 (window a))

noncomputable def slack (a : Range) (o : Data) (k : ℕ) :=
  resolutionCost a o.n o.s o.t o.ε (realRow o.raw)/2^k

include h he hp ht
theorem close (k : ℕ) :
    let J := Cut.br (output o P k)
    valueAt o a o.t u-J.1 ∈ Set.Icc 0 (slack a o k) ∧
    J.2-valueAt o a o.t l ∈ Set.Icc 0 (slack a o k) := by
  have hl := aimed h hp he k false
  have hu := aimed h hp he k true
  obtain ⟨p,q,h₀,hs,_⟩ := underlying h he
  have hn := h.length
  have hv := (factor h he ht.1).2
  have hx : 0 < (start a o.n o.s o.ε (realRow o.raw)).1 :=
    (floor_pos a o.n).trans_le (le_max_left _ _)
  have hg := controlled h₀ (by omega) ht.1 hl
  have hf := controlled h₀ (by omega) ht.1 hu
  have h₁ := (limits_first h₀).trans_le hs
  rw [readout h]
  refine ⟨⟨sub_nonneg.mpr (decreasing (h₁.trans_le he.ordered) hu.upper hv),?_⟩,
    ⟨sub_nonneg.mpr (decreasing (hx.trans_le hl.left) hl.lower hv),?_⟩⟩
  · exact (sub_le_sub_right (decreasing (hx.trans_le hu.left) hu.lower hv) _).trans hf
  exact (sub_le_sub_left (decreasing h₁ hl.upper hv) _).trans hg

theorem shock_error (k : ℕ) (ha : Measured D g y₀ α o P A) :
    |readShock D g y₀ α L hL A o.t-↑(Cut.mid (output o P k))| ≤ (rad (output o P k):ℝ) := by
  obtain ⟨hl,hu⟩ := close h he hp ht k
  have hv := (heat_range D g y₀ α L hL h he ht _).mp ⟨A,ha,rfl⟩
  rw [←Cut.mid_real,←radius_cast,Cut.mid,Hermite.radius,abs_le]
  constructor <;> linarith only [hl.1,hu.1,hv.1,hv.2]

theorem radius_tight (k : ℕ) :
    (rad (output o P k):ℝ)-risk o a o.t l u ∈ Set.Icc 0 (slack a o k) := by
  obtain ⟨hl,hu⟩ := close h he hp ht k
  rw [←radius_cast,Hermite.radius,risk]
  exact ⟨by linarith only [hl.1,hu.1],by linarith only [hl.2,hu.2]⟩

theorem near {η : ℚ} (hη : 0<η) :
    let k := roundsQ o η
    (rad (output o P k):ℝ) < risk o a o.t l u + η := by
  intro k
  have hs : slack a o k < η := by
    rw [slack,show k=roundsQ o η from rfl,depth_cast o h.model]
    exact enough _ (by exact_mod_cast hη)
  linarith only [(radius_tight h he hp ht k).2,hs]

end Kasumi.Condition
#print axioms Kasumi.Condition.close
#print axioms Kasumi.Condition.shock_error
#print axioms Kasumi.Condition.radius_tight
#print axioms Kasumi.Condition.near
