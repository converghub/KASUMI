import ConditionGeneralRisk
import ConditionGeneralEdge

/-! The same a posteriori excess tolerance is valid without filling in any interior holes in the feasible set. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {S : List Band} {P : List Device}
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {l u t K : ℝ} {H : List ℝ}
variable (h : Basis o a) (he : Extremes o S l u)
variable (ht : (o.t:ℝ)∈Set.Icc 0 (window a))
include h he ht
theorem broad_close (k : ℕ) :
    let J := Cut.br (signal o S k)
    valueAt o a o.t u-J.1 ∈ Set.Icc 0 (slack a o k) ∧
    J.2-valueAt o a o.t l ∈ Set.Icc 0 (slack a o k) := by
  have hl := broad_bracket h he.lower k
  have hu := broad_bracket h he.upper k
  obtain ⟨p,q,h₀,hs,_⟩ := preimage h he
  have hn := h.length
  have hv := (broad_factor h he ht.1).2
  have hx : 0 < (start a o.n o.s o.ε (realRow o.raw)).1 :=
    (floor_pos a o.n).trans_le (le_max_left _ _)
  have hg := controlled h₀ (by omega) ht.1 hl
  have hf := controlled h₀ (by omega) ht.1 hu
  have h₁ := (limits_first h₀).trans_le hs
  rw [signal_read h]
  refine ⟨⟨sub_nonneg.mpr (decreasing (h₁.trans_le (ordered he)) hu.upper hv),?_⟩,
    ⟨sub_nonneg.mpr (decreasing (hx.trans_le hl.left) hl.lower hv),?_⟩⟩
  · exact (sub_le_sub_right (decreasing (hx.trans_le hu.left) hu.lower hv) _).trans hf
  exact (sub_le_sub_left (decreasing h₁ hl.upper hv) _).trans hg

theorem broad_shock_error (k : ℕ) (ha : Conforms D g y₀ α o S A) :
    |readShock D g y₀ α L hL A o.t-↑(Cut.mid (signal o S k))| ≤ (rad (signal o S k):ℝ) := by
  obtain ⟨hl,hu⟩ := broad_close h he ht k
  have hv := physical_band D g y₀ α L hL h he ht ha
  rw [←Cut.mid_real,←radius_cast,Cut.mid,Hermite.radius,abs_le]
  constructor <;> linarith only [hl.1,hu.1,hv.1,hv.2]

theorem broad_radius_tight (k : ℕ) :
    (rad (signal o S k):ℝ)-risk o a o.t l u ∈ Set.Icc 0 (slack a o k) := by
  obtain ⟨hl,hu⟩ := broad_close h he ht k
  rw [←radius_cast,Hermite.radius,risk]
  exact ⟨by linarith only [hl.1,hu.1],by linarith only [hl.2,hu.2]⟩

theorem broad_near {η : ℚ} (hη : 0<η) :
    let k := roundsQ o η
    (rad (signal o S k):ℝ) < risk o a o.t l u + η := by
  intro k
  have hs : slack a o k < η := by
    rw [slack,show k=roundsQ o η from rfl,depth_cast o h.model]
    exact enough _ (by exact_mod_cast hη)
  linarith only [(broad_radius_tight h he ht k).2,hs]

end Kasumi.Condition
#print axioms Kasumi.Condition.broad_close
#print axioms Kasumi.Condition.broad_shock_error
#print axioms Kasumi.Condition.broad_radius_tight
#print axioms Kasumi.Condition.broad_near
