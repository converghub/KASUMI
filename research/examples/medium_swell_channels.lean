import medium_swell_motion

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

def share : Fin 4 → ℝ := ![33,41,26,48]
def passive (v : Duo) (i : Fin 4) := ⟪channel i,v⟫^2

theorem passive_split (v : Duo) : 16 * passive v 2 + 3 * passive v 3 =
    12 * passive v 0 + 4 * passive v 1 := by
  norm_num [passive,show channel 2 = vec2 1 (5/4) from rfl,show channel 3 = vec2 0 1 from rfl,
      show channel 0 = vec2 1 1 from rfl,show channel 1 = vec2 1 2 from rfl,vec2_work,vec2_zero,vec2_one]
  ring

theorem passive_limit (v : Duo) (i : Fin 4) :
    74 * passive v i ≤ share i * ∑ j, passive v j := by
  let A := v 0 + v 1
  let B := v 1
  let D : Fin 4 → ℝ := ![5*A+33/4*B,7*A-13/4*B,2*A+7*B,12*A+5*B]
  have h : share i * ∑ j, passive v j - 74 * passive v i = (D i)^2 := by
    fin_cases i <;> norm_num [D,A,B,share,passive,show channel 2 = vec2 1 (5/4) from rfl,show channel 3 = vec2 0 1 from rfl,
      show channel 0 = vec2 1 1 from rfl,show channel 1 = vec2 1 2 from rfl,vec2_work,vec2_zero,vec2_one,
      Fin.sum_univ_four] <;> norm_num [channel,vec2_work,vec2_zero,vec2_one] <;> ring
  exact sub_nonneg.mp (h.symm ▸ sq_nonneg (D i) : 0 ≤ share i * ∑ j, passive v j - 74 * passive v i)

variable {M T t : ℝ} {x : ℝ → State Ocean}
    (hx : OrdinaryMotion (swell M) 0 0 T x) (ht : t ∈ Icc 0 T)
include hx

theorem passive_rate (s : ℝ) (hs : s ∈ Icc 0 T) (i : Fin 4) :
    HasDerivAt (fun u => (x u).2.2.1 i)
      (factor (swell M) (x s).2.2 * passive (streamPick (x s).2.1) i) s := by
  have hd := hasDerivAt_pi.mp (first_rate (hx.2 s hs).2.2.2) i
  simp only [changes,swell_loss] at hd
  exact hd

include ht

/-- The fourth passive total can be recovered from the other three.
This is a test of this particular choice of readouts. -/
theorem channel_check :
    16 * (x t).2.2.1 2 + 3 * (x t).2.2.1 3 =
      12 * (x t).2.2.1 0 + 4 * (x t).2.2.1 1 := by
  let f := fun s => 16 * (x s).2.2.1 2 + 3 * (x s).2.2.1 3 -
    (12 * (x s).2.2.1 0 + 4 * (x s).2.2.1 1)
  have hz (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt f 0 s := by
    have h := passive_rate hx s hs
    refine ((((h 2).const_mul 16).add ((h 3).const_mul 3)).sub
      (((h 0).const_mul 12).add ((h 1).const_mul 4))).congr_deriv ?_
    linear_combination factor (swell M) (x s).2.2 * passive_split (streamPick (x s).2.1)
  have hh := trace_affine ht hz
  simpa [f,hx.1,start,sub_eq_zero] using hh

theorem channel_limit (i : Fin 4) :
    74 * (x t).2.2.1 i ≤ share i * (∑ j, (x t).2.2.1 j) := by
  let f := fun s => 74 * (x s).2.2.1 i - share i * ∑ j, (x s).2.2.1 j
  have he : f t ≤ f 0 + t * 0 := by
    apply cap_path ht.1
    intro s hs
    have hd := passive_rate hx s ⟨hs.1,hs.2.trans ht.2⟩
    have h := HasDerivAt.sum (A:=fun j u => (x u).2.2.1 j) (u:=Finset.univ)
      (A':=fun j => factor (swell M) (x s).2.2 * passive (streamPick (x s).2.1) j)
      (fun j _ => hd j)
    refine ⟨_,((hd i).const_mul 74).sub (h.const_mul (share i)),?_⟩
    rw [← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (passive_limit (streamPick (x s).2.1) i)
      (factor_positive (swell M) (x s).2.2).le]
  simpa [f,hx.1,start,sub_nonpos] using he

theorem five_bounds :
    (∀ i, (x t).2.2.1 i ∈ Icc 0 (share i * (incident M)^2/148)) ∧
      (x t).2.2.2.1 ∈ Icc 0 ((incident M)^2/4) := by
  obtain ⟨hp,hs,_⟩ := losses hx ht
  have hg := (swell_limits hx ht).2
  have hk := Finset.sum_nonneg (s:=Finset.univ) fun i _ => hp i
  have hn := sq_nonneg (streamPick (x t).1 0)
  unfold heat at hg
  refine ⟨fun i => ⟨hp i,?_⟩,hs,by linarith only [hg,hk,hn]⟩
  have hi : 0 ≤ share i := by fin_cases i <;> norm_num [share]
  have he : (∑ j, (x t).2.2.1 j) ≤ (incident M)^2/2 := by linarith only [hs,hg,hn]
  linarith only [channel_limit hx ht i,mul_le_mul_of_nonneg_left he hi]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.passive_split
#print axioms Kasumi.FreeBoundary.Medium.passive_limit
#print axioms Kasumi.FreeBoundary.Medium.passive_rate
#print axioms Kasumi.FreeBoundary.Medium.channel_check
#print axioms Kasumi.FreeBoundary.Medium.channel_limit
#print axioms Kasumi.FreeBoundary.Medium.five_bounds
