import CompactComparison
import CompactUniform

/-! An absolute output width budget of 1/(10·2^k) for k subdivisions, independent of N, the pressure ratio, all sensor parameters, and the number of channels. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}
variable {P : Fin m → Channel ℚ} {b l w d e : ℚ} {q₀ : ℝ}
variable {C : Fin m → Channel ℝ}
open PressureScan
variable {full : ℚ} {box : ℚ × ℚ}
variable (hn : 2≤N) (hb : (b:ℝ)=base a) (hd : (d:ℝ)=depthOf a)
    (h : Valid (liftAll P))

theorem duration (a : Range) :
    32*window a/base a = 2*(a.lo-1)/((3*a.lo+1)*(a.lo+3)) := by
  have h₀ := sub_pos.mpr a.strong
  have h₁ : 0<a.lo := by linarith only [h₀]
  have hh : 1+(a.lo+3)/(2*(a.lo-1))=(3*a.lo+1)/(2*(a.lo-1)) := by
    field_simp;ring
  rw [window,speed,base,hh]
  field_simp;ring

theorem tight_clock (ht : t∈Set.Icc (0:ℝ) (window a)) :
    32*t/base a ≤ (2-Real.sqrt 3)/4 := by
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0:ℝ)≤32))
    (floor_pos a).le).trans
  have hl : 0<a.lo := by linarith only [a.strong]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  rw [duration,show (2-Real.sqrt 3)/4=2/(16+8*Real.sqrt 3) by
    field_simp;nlinarith only [hs]]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := sq_nonneg (Real.sqrt 3*(a.lo-1)-4)
  nlinarith only [he,congrArg (fun x : ℝ => x*(a.lo-1)^2) hs]

theorem fractional (ht : t∈Set.Icc (0:ℝ) (window a)) (hxy : x≤y)
    (hk : y-x<1/2^k) : 32*t*(10/7*(y-x)/base a) < 1/10/2^k := by
  have hh := tight_clock ht
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have hp := Real.sqrt_nonneg (3:ℝ)
  have he : 32*t/base a*(10/7) ≤ 1/10 := by
    have hv : (43:ℝ)/25≤Real.sqrt 3 := by nlinarith only [hs,hp]
    linarith only [hh,hv]
  apply lt_of_le_of_lt (b:=(1:ℝ)/10*(y-x))
  · convert mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hxy) using 1;ring
  convert mul_lt_mul_of_pos_left hk (by norm_num : (0:ℝ)<1/10) using 1
  ring

theorem scaled_width (hx : x≤z) (hy : z≤y) (hu : y≤q) (hq : q<1)
    (hh : y-x≤q/2^k) : y-x<1/2^k ∧ x<1 ∧ y<1 := by
  exact ⟨hh.trans_lt (div_lt_div_of_pos_right hq (by positivity)),
    hx.trans_lt (hy.trans_lt (hu.trans_lt hq)),hu.trans_lt hq⟩

include hn hb hd h
theorem bounded (ht : (w:ℝ)∈Set.Icc (0:ℝ) (window a)) (k : ℕ) :
    let J := band N b d w P k
    radius a N (liftAll P) (w:ℝ) ∈ Set.Icc (J.1:ℝ) (J.2:ℝ) ∧
      (J.2:ℝ)-(J.1:ℝ) < 1/10/2^k := by
  let X := steps N b d P k
  let q := shrink N (base a) (depthOf a)
  have he := positions hn hb hd h k
  have hl : 0≤(X.1:ℝ) := by exact_mod_cast he.low
  have hh : (X.2:ℝ)≤q := by
    rw [show q=(shrink (R:=ℚ) N b d:ℝ) by rw [cast_shrink,hb,hd]]
    exact_mod_cast he.high
  have hu : (X.2:ℝ)-X.1≤q/2^k := by
    rw [show q=(shrink (R:=ℚ) N b d:ℝ) by rw [cast_shrink,hb,hd]]
    exact_mod_cast he.size
  have hs : (X.1:ℝ)≤X.2 := he.near.trans he.far
  obtain ⟨hs',hx,hy⟩ := scaled_width he.near he.far hh (range N (floor_pos a) (width_nonneg a)).2 hu
  have hx' : (X.1:ℝ)∈Set.Icc (0:ℝ) q := ⟨hl,hs.trans hh⟩
  have hy' : (X.2:ℝ)∈Set.Icc (0:ℝ) q := ⟨hl.trans hs,hh⟩
  have h₀ := limit_bounds hn h a
  simp only [band,cast_level,hb,←optimal hn h]
  refine ⟨⟨ordered hn ht.1 a hx' h₀ he.near,ordered hn ht.1 a h₀ hy' he.far⟩,?_⟩
  exact (width hn ht.1 (floor_pos a) ⟨hl,hx⟩ ⟨hl.trans hs,hy⟩ hs).trans_lt
    (fractional ht hs hs')

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.duration
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.tight_clock
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.fractional
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.scaled_width
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.bounded
