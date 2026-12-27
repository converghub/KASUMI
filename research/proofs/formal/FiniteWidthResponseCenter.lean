import FiniteWidthResponseScalar

/-! The ordinary optimal-recovery half-diameter formula and the special explicit realization. A quadratic counterexample shows why the latter needs extra geometry. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {F : ℝ → ℝ}

theorem local_center (hd : 0≤d) (hb : Budget p 1 (2*d) (2*A))
    (hv : v∈Icc (0:ℝ) 1) :
    ∃ y, ∀ x∈Icc (0:ℝ) 1, |x-v|≤d → |p.eval x-y|≤A := by
  have hs := clipped hv (v:=v) (d:=d) (by simpa using hd)
  obtain ⟨u,hu,hu'⟩ := isCompact_Icc.exists_isMaxOn ⟨v,hs⟩ p.continuousOn
  obtain ⟨l,hl,hl'⟩ := isCompact_Icc.exists_isMinOn ⟨v,hs⟩ p.continuousOn
  have hw : |u-l|≤2*d := by
    rw [abs_le]
    constructor <;> linarith only [hu.1,hu.2,hl.1,hl.2,clip_width d v]
  have he := (abs_le.mp (both_orders hb (unclipped hu).1 (unclipped hl).1 hw)).2
  refine ⟨(p.eval l+p.eval u)/2,?_⟩
  intro x hx hh
  have hx' := clipped hx hh
  exact abs_le.mpr ⟨by linarith only [he,show p.eval l≤p.eval x from hl' hx'],
    by linarith only [he,show p.eval x≤p.eval u from hu' hx']⟩

theorem response_iff (hd : 0≤d) :
    (∃ F, Responsive d p F A) ↔ Budget p 1 (2*d) (2*A) := by
  refine ⟨fun ⟨_,hf⟩ => halves hf,?_⟩
  intro h
  choose! F hf using fun v hv => local_center hd h (v:=v) hv
  exact ⟨F,fun x hx v hv he => hf v hv x hx he⟩

theorem response_family (hn : 1≤n) (hd : 2*d∈Ioo (0:ℝ) 1) (hp : Lobe.admissible n p) :
    (∃ F, Responsive d p F (amount n (2*d)/2)) ↔
    Eligible n (2*d) ∧ ∃ c : ℝ, p=design n (2*d)+C c := by
  rw [response_iff (by linarith only [hd.1]),mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  exact exact_family hn hd hp

theorem response_floor (hn : 1≤n) (hd : 2*d∈Ioo (0:ℝ) 1)
    (hp : Lobe.admissible n p) (h : Responsive d p F A) : amount n (2*d)/2≤A :=
  (div_le_iff₀' (by norm_num : (0:ℝ)<2)).mpr (floor_bound hn hd ⟨_,hp,halves h⟩)

theorem endpoint_optimal (hn : 1≤n) (h : Eligible n (2*d)) :
    IsLeast {A : ℝ | ∃ p F, Lobe.admissible n p ∧ Responsive d p F A}
      (amount n (2*d)/2) :=
  ⟨⟨_,_,design_monic hn h.1,response_formula hn h⟩,
    fun _ ⟨_,_,hp,he⟩ => response_floor hn h.1 hp he⟩

theorem wrong_window :
    Responsive (1/2) (X^2-X) (fun _ => -(1/8)) (1/8) ∧
    ¬ Responsive (1/2) (X^2-X) (endpoints (X^2-X) (1/2)) (1/8) := by
  constructor
  · intro x hx _ _ _
    rw [eval_sub,eval_pow,eval_X,abs_le]
    constructor <;> nlinarith only [sq_nonneg (x-1/2),mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  intro h
  have hm : (1/2:ℝ)∈Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hh := h _ hm _ hm (by norm_num)
  norm_num [endpoints,eval_sub,eval_pow,eval_X,leftEnd,rightEnd,max_def,min_def] at hh
  linarith only [(abs_le.mp hh).2]

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.local_center
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.response_iff
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.response_family
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.response_floor
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.endpoint_optimal
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.wrong_window
