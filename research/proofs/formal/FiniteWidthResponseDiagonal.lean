import FiniteWidthResponseLists
import FiniteWidthResponseCenter

/-! A repeated raw sample and two opposed lower-sum perturbations force a scalar rule even from a nonlinear whole-list response. This gives an exact reduction at every width. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {E : ℕ → ℝ} {R : List ℝ → ℝ}

def diagonal_response (m : ℕ) (R : List ℝ → ℝ) (v : ℝ) := R (List.replicate m v)/m

theorem shifted_replica (hp : Lobe.admissible n p) (m : ℕ)
    (R : List ℝ → ℝ) (x v : ℝ) (E : ℕ → ℝ) :
    powers (List.replicate m x) (n+1)-feedback n p R
      (shifted p E (powers (List.replicate m x))) (List.replicate m v)=
    m*p.eval x-R (List.replicate m v)+Lobe.surcharge n p E := by
  rw [←Lobe.recovers hp,Lobe.combine,feedback,←shift_exact p n E (powers (List.replicate m x))]
  simp only [testSum,List.map_replicate,List.sum_replicate,nsmul_eq_mul]
  ring

theorem diagonal_forced (hp : Lobe.admissible n p) (hm : 0<m) (he : ∀ i≤n, 0≤E i)
    (h : Responds n m d E p R A) :
    Responsive d p (diagonal_response m R) ((A-Lobe.surcharge n p E)/m) := by
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  intro x hx v hv hd
  have ht := h _ _ _ List.length_replicate (replica m hx hv hd) (shift_valid he p _)
  have hu := h _ _ _ List.length_replicate (replica m hx hv hd) (shift_reverse he p _)
  rw [shifted_replica hp,abs_le] at ht
  rw [shifted_replica hp,surcharge_neg,abs_le] at hu
  rw [diagonal_response,le_div_iff₀' hm',←abs_of_pos hm',←abs_mul,mul_sub,
    abs_of_pos hm',mul_div_cancel₀ _ hm'.ne',abs_le]
  constructor <;> linarith only [ht.2,hu.1]

theorem responds_iff (hp : Lobe.admissible n p) (hm : 0<m) (hd : 0≤d)
    (he : ∀ i≤n, 0≤E i) :
    (∃ R, Responds n m d E p R A) ↔
    Budget p 1 (2*d) (2*((A-Lobe.surcharge n p E)/m)) := by
  refine ⟨fun ⟨_,h⟩ => halves (diagonal_forced hp hm he h),?_⟩
  intro hb
  obtain ⟨F,hF⟩ := (response_iff hd).mpr hb
  have hu := response_total hp hF m E
  rw [mul_div_cancel₀ _ (by positivity : (m:ℝ)≠0),sub_add_cancel] at hu
  exact ⟨_,hu⟩

theorem equivalent_box (hp : Lobe.admissible n p) (hm : 0<m) (hd : 0≤d)
    (he : ∀ i≤n, 0≤E i) :
    (∃ R, Responds n m d E p R (m*B+Lobe.surcharge n p E)) ↔ Budget p 1 (2*d) (2*B) := by
  rw [responds_iff hp hm hd he,add_sub_cancel_right,mul_div_cancel_left₀ _ (by positivity : (m:ℝ)≠0)]

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.shifted_replica
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.diagonal_forced
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.responds_iff
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.equivalent_box
