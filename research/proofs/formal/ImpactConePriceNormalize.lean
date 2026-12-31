import ImpactConePriceFace

/-! Normalize the extra multiplier. Feasibility rules out the zero case, including when all closed feasible points lie on a proper face. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]
variable {A : J → I → K} {b v : I → K} {u d x z : J → K} {t B : K}


theorem charge_pos (hd : ∀ j, 0 ≤ d j) (hf : Fits A b d)
    (h : Charges A b u d B t v) : 0 < t := by
  rcases h.1.eq_or_lt with hz|hp
  · subst t
    exfalso
    apply (strict_iff hd).mpr _ hf
    simp only [Charges,zero_mul,sub_zero] at h
    exact ⟨v,h.2⟩
  exact hp

theorem normalize (ht : 0 < t) (h : Charges A b u d B t v) :
    ∃ w, Supports A u w ∧ pair w b ≤ B ∧ pair w b < B + shifted A u d w := by
  obtain ⟨_,hv,ha,hb,hc⟩ := h
  let w : I → K := fun i => v i/t
  have he (a : I → K) : t*pair w a = pair v a := by
    simp only [pair,w,mul_sum]
    exact sum_congr rfl fun i _ => by rw [←mul_assoc,mul_div_cancel₀ _ ht.ne']
  refine ⟨w,⟨fun i => div_nonneg (hv i) ht.le,fun j => le_of_mul_le_mul_left ?_ ht⟩,
    le_of_mul_le_mul_left ?_ ht,lt_of_mul_lt_mul_left ?_ ht.le⟩
  · rw [he]
    exact ha j
  · rwa [he]
  rw [he,mul_add,shifted,mul_sum]
  have hh : ∀ j, t*(d j*(pair w (A j)-u j)) = d j*(pair v (A j)-t*u j) := by
    intro j
    rw [mul_left_comm,mul_sub,he]
  simp only [hh]
  linarith only [hc]

theorem raw_strict_iff (hd : ∀ j, 0 ≤ d j) (hf : Fits A b d) :
    (∀ x, Pattern d x → Rows A b x → pair u x < B) ↔
      ∃ v, Supports A u v ∧ pair v b ≤ B ∧ pair v b < B + shifted A u d v := by
  rw [misses,strict_iff hd]
  constructor
  · rintro ⟨w,hw⟩
    have hh := (charge_iff w).mp hw
    exact normalize (charge_pos hd hf hh) hh
  rintro ⟨v,hv,hb,hc⟩
  let w : Option I → K := fun k => Option.elim k 1 v
  refine ⟨w,(charge_iff w).mpr ?_⟩
  change Charges A b u d B 1 v
  simp only [Charges,one_mul]
  refine ⟨zero_le_one,hv.1,hv.2,hb,?_⟩
  unfold shifted at hc
  linarith only [hc]

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.charge_pos
#print axioms Kasumi.Impact.Cone.Price.normalize
#print axioms Kasumi.Impact.Cone.Price.raw_strict_iff
