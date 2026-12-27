import LobeScale

/-! The severe factor 4^N has disappeared after propagating the error through the corrected measurement. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic.Lobe
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}
variable {v r : ℝ}
open PressureScan
variable {b δ τ R : ℚ}
open Transfer.Compact.Packet
variable (I : Input 0) (R₀ : ℚ)
variable {σ η : ℚ} {o : Ordering}
open Polynomial.Chebyshev
variable {p q : ℝ[X]}
variable {U V : List ℝ} {F G : ℝ → ℝ} {H A E : ℕ → ℝ}
variable (D₀ : ℝ) (g₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {T₀ : Train a} {t₀ : ℝ} {J : List ℝ} {u : History a n}

theorem ends (hn : 0<N) : coefficient N N=4*N := by
  have h (i : ℕ) : aliasIndex N N i=i := by unfold aliasIndex;omega
  have hl : ∑ i∈Finset.range (2*N), mask N N i=2*N := by
    rw [Finset.sum_eq_single_of_mem 0 (mem_range.mpr (by omega : 0<2*N))]
    · simp [mask,h]
    intro j hj h₀
    have hh := mem_range.mp hj
    have hn' : ¬2*N∣j := fun hd => not_le.mpr hh (Nat.le_of_dvd (by omega) hd)
    rw [mask,h,if_neg (by exact_mod_cast hn')]
  rw [coefficient,Finset.sum_range_succ,hl,mask,h,if_pos (dvd_refl _),Nat.choose_self]
  omega

theorem first_budget (hn : 0<N) (x : ℝ) : allowance N N x=2*(x/4)^N := by
  rw [allowance,visibility,ends hn,Nat.cast_mul,Nat.cast_ofNat]
  field_simp;ring

def budget (N : ℕ) (x : ℝ) := x^N/(4*N)

theorem divider (n : ℕ) (x d : ℝ) :
    (lip n:ℝ)*d≤allowance (n+1) (n+1) x ↔ d≤budget (n+1) x := by
  rw [←le_div_iff₀' (lip_pos n),first_budget (by omega),budget,Nat.cast_add,Nat.cast_one,
    lip,div_pow,pow_succ (4:ℝ)]
  apply iff_of_eq
  congr 1
  field_simp
  ring

theorem rule (hn : 1≤n) (hd : 0≤d) (ht : 0<t) (hv : Admits a v) (hy : v<a.hi) :
    oneRadius a (n+1) (n+1) 0 ((lip n:ℝ)*d) t≤rateGoal a (n+1) t v ↔
      d≤budget (n+1) (percent a v) := by
  rw [pure_power (by omega) le_rfl (mul_nonneg (lip_pos n).le hd) ht hv hy,divider]

end Kasumi.Buried.Moment.Higher.Optic.Lobe
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.ends
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.first_budget
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.divider
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.rule
