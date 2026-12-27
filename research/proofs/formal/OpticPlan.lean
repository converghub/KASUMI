import OpticSearch

/-! The selected degree gives the sharp uniform guarantee if any shifted power with the same normalized half-width does. After j doublings the binary search makes j+1 threshold tests. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}
variable {v r : ℝ}
open PressureScan
variable {b δ τ R : ℚ}
variable (h : Trial a N b δ τ R v)

def Terminates (N : ℕ) (b δ τ R : ℚ) := ∃ j, double N b δ τ R j=true
def degree (N : ℕ) (b δ τ R : ℚ) (he : Terminates N b δ τ R) :=
  let j := Nat.find he
  divide (quickTest N b δ τ R (N+2^j)).get j N

include h
theorem choice (he : Terminates N b δ τ R) :
    First N (percent a v) (degree N b δ τ R he) := by
  have hn : 0<N := lt_of_lt_of_le (by decide : (0:ℕ)<2) h.order
  obtain ⟨hx,hy⟩ := relative_width h.left h.right
  obtain ⟨k,hk⟩ := selected hn hx hy
  have hd := Nat.find_spec he
  rw [double,rule hn,from_first h hk _ (Nat.le_add_right _ _)] at hd
  rw [degree,rule hn,divide_exact (from_first h hk) le_rfl hk.start hd]
  exact hk

theorem rounds (he : Terminates N b δ τ R) (hj : 0<Nat.find he) :
    N+2^(Nat.find he-1)<degree N b δ τ R he ∧
    degree N b δ τ R he≤N+2^Nat.find he := by
  have hn : 0<N := lt_of_lt_of_le (by decide : (0:ℕ)<2) h.order
  have hh := choice h he
  have hi := Nat.find_spec he
  have hj' := Nat.find_min he (by omega : Nat.find he-1<Nat.find he)
  rw [double,rule hn,from_first h hh _ (Nat.le_add_right _ _)] at hi hj'
  exact ⟨not_le.mp hj',hi⟩

theorem shift_optimal (he : Terminates N b δ τ R) (hs : 0≤s) (hp : 0≤e)
    (h₁ : oneRadius a N i s e τ≤(R:ℝ)) :
    oneRadius a N (degree N b δ τ R he) 0 e τ≤(R:ℝ) := by
  have hk := choice h he
  rw [h.target] at h₁ ⊢
  exact (pure_power h.order hk.start hp h.time ⟨h.left.le,h.right.le⟩ h.right).mpr
    (necessary h.order h.left h.right hk hs hp h.time h₁)

end Kasumi.Buried.Moment.Higher.Optic
#print axioms Kasumi.Buried.Moment.Higher.Optic.choice
#print axioms Kasumi.Buried.Moment.Higher.Optic.rounds
#print axioms Kasumi.Buried.Moment.Higher.Optic.shift_optimal
