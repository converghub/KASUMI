import LobeContrast

/-! No lower-degree polynomial correction can have a smaller global Lipschitz constant, even if its coefficients are allowed to be arbitrary reals. -/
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

def admissible (n : ℕ) (p : ℝ[X]) := p.natDegree≤n+1 ∧ p.coeff (n+1)=1
def gain (p : ℝ[X]) (B : ℝ) := ∀ x∈Icc (0:ℝ) 1, ∀ y∈Icc (0:ℝ) 1,
    |p.eval x-p.eval y|≤B*|x-y|

theorem bounded (hg : gain p B) : ∀ x∈Icc (0:ℝ) 1, |(derivative p).eval x|≤B := by
  have h₀ : 0≤B := by
    have h := hg 1 ⟨zero_le_one,le_rfl⟩ 0 ⟨le_rfl,zero_le_one⟩
    simpa using (abs_nonneg _).trans h
  have hl : LipschitzOnWith ⟨B,h₀⟩ (fun x => p.eval x) (Icc (0:ℝ) 1) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.dist_eq,Real.dist_eq];exact hg x hx y hy
  have hh : ∀ x∈Ioo (0:ℝ) 1, |(derivative p).eval x|≤B := by
    intro x hx
    have hd := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx.1 hx.2) hl
    rw [(p.hasDerivAt x).deriv,Real.norm_eq_abs] at hd
    exact hd
  intro x hx
  rw [←closure_Ioo (by norm_num : (0:ℝ)≠1)] at hx
  exact le_on_closure (g:=fun _ => B) (f:=fun t => |(derivative p).eval t|) hh
    (derivative p).continuous.abs.continuousOn continuousOn_const hx

theorem lower (hn : 1≤n) (hp : admissible n p) (hg : gain p B) : (lip n:ℝ)≤B := by
  have hw : (derivative p).natDegree≤n := (natDegree_derivative_le _).trans
    (Nat.sub_le_iff_le_add.mpr hp.1)
  have hc := dual hn hw (bounded hg)
  have ha : amplitude yard n=4*(n:ℝ)/4^n := by
    rw [amplitude,show span yard/2=1/4 by norm_num [yard,span],div_pow,one_pow]
    ring
  rw [coeff_derivative,hp.2,one_mul,abs_of_pos (by positivity),ha] at hc
  have h₁ : (0:ℝ)<n := by positivity
  unfold lip
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ h₁
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)] at hc
  linarith only [hc]

theorem tight (hn : 1≤n) :
    IsLeast {B : ℝ | ∃ p, admissible n p ∧ gain p B} (lip n) :=
  ⟨⟨decode n,⟨primitive_degree ..,monic hn⟩,fun _ hx _ hy => stability n hx hy⟩,
    fun _ ⟨_,hp,hg⟩ => lower hn hp hg⟩

end Kasumi.Buried.Moment.Higher.Optic.Lobe
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.bounded
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.lower
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.tight
