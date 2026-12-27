import FiniteWidthNecessary
import FiniteWidthCritical

/-! The physical pressure coordinate is x in [0,1] and the unit-step coordinate is x/d. The quantity amount is the sharp fixed-step cost in physical coordinates. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic

def ratio {K : Type} [_root_.Field K] (x : K) := x/(1-x)
def effective {K : Type} [_root_.Field K] (n : ℕ) (x : K) := x*(1-x)^n
def amount {K : Type} [_root_.Field K] (n : ℕ) (x : K) := Lobe.lip n*effective n x
def Eligible (n : ℕ) (d : ℝ) := d∈Ioo (0:ℝ) 1 ∧ Active n (ratio d)
def design (n : ℕ) (d : ℝ) :=
  C (sign n*amount n d)*zoom (potential n (ratio d)) d⁻¹
def rescale (n : ℕ) (d : ℝ) (p : ℝ[X]) :=
  C (sign n/amount n d)*zoom p d

theorem ratio_pos (hd : d∈Ioo (0:ℝ) 1) : 0<ratio d :=
  div_pos hd.1 (sub_pos.mpr hd.2)

theorem effective_pos (hd : d∈Ioo (0:ℝ) 1) (n : ℕ) : 0<effective n d :=
  mul_pos hd.1 (pow_pos (sub_pos.mpr hd.2) _)

theorem amount_pos (hd : d∈Ioo (0:ℝ) 1) (n : ℕ) : 0<amount n d :=
  mul_pos (Lobe.lip_pos n) (effective_pos hd n)

theorem ratio_inc (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) :
    ratio x≤ratio y ↔ x≤y := by
  rw [ratio,ratio,div_le_div_iff₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)]
  constructor <;> intro hh <;> linarith only [hh]

theorem shorter (hn : 1≤n) (hx : 0<x) (he : x≤d) (h : Eligible n d) : Eligible n x := by
  have hu := show x∈Ioo (0:ℝ) 1 from ⟨hx,he.trans_lt h.1.2⟩
  exact ⟨hu,active_down hn (ratio_pos hu) ((ratio_inc hu h.1).mpr he) h.2⟩

theorem critical_width (hn : 1≤n) (hr : Critical n r) (hd : d∈Ioo (0:ℝ) 1) :
    Eligible n d ↔ d≤r/(1+r) := by
  rw [Eligible,and_iff_right hd,active_range hr hn (ratio_pos hd),ratio,
    div_le_iff₀ (sub_pos.mpr hd.2),le_div_iff₀ (add_pos one_pos hr.1)]
  constructor <;> intro hh <;> linarith only [hh]

theorem basic_width (hn : 1≤n) (hd : 0<d) (hs : d≤1/((n:ℝ)^2+1)) : Eligible n d := by
  have ht := (le_div_iff₀ (by positivity : 0<(n:ℝ)^2+1)).mp hs
  have hu : d∈Ioo (0:ℝ) 1 := ⟨hd,by linarith only [ht,mul_pos hd (by positivity : 0<(n:ℝ)^2)]⟩
  refine ⟨hu,safe_active hn (ratio_pos hu) ?_⟩
  rw [safe,ratio,←mul_div_assoc,div_le_iff₀ (sub_pos.mpr hu.2)]
  linarith only [ht]

theorem requested_width (hn : 1≤n) (hd : 0<d) (hs : d≤1/(2*(n:ℝ)^2)) : Eligible n d := by
  apply basic_width hn hd
  apply hs.trans
  have hu : 1≤(n:ℝ) := by exact_mod_cast hn
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [hu])

theorem edge_scaled (hd : d∈Ioo (0:ℝ) 1) : d*edge (ratio d)=1 := by
  have hu := hd.1
  have hv := sub_pos.mpr hd.2
  rw [edge,ratio]
  field_simp

theorem design_monic (hn : 1≤n) (hd : d∈Ioo (0:ℝ) 1) :
    Lobe.admissible n (design n d) := by
  have hu := hd.1
  have hv := sub_pos.mpr hd.2
  refine ⟨(natDegree_C_mul_le ..).trans (zoom_width (potential_width ..) _),?_⟩
  rw [design,coeff_C_mul,zoom_coeff,potential_top hn,amount,Lobe.lip,effective,ratio,
    div_pow,inv_pow,pow_succ d]
  rcases sign_cases n with ht|ht <;> rw [ht] <;> field_simp <;> ring

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.ratio_pos
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.effective_pos
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.amount_pos
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.ratio_inc
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.shorter
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.critical_width
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.basic_width
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.requested_width
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.edge_scaled
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.design_monic
