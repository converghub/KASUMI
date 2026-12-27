import ConditionAffine

/-! Exterior origins and even differences k−N give a fixed sign of the normalized Nth derivative. A sign change covers the upper exterior as well. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open Buried.Moment Buried.Moment.Higher

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : PressureScan.Data} {P : List Device} {S : List Band} {f : Device}
variable {grid : List ℚ} {η : ℚ}

variable {p q : Pol} {n : ℕ}

def exteriorClass (o : Data) (f : Device) :=
  f.origin≤o.lo ∨ o.hi≤f.origin ∨ Even (f.degree-o.n)

def upside (o : Data) (f : Device) :=
  decide (o.hi≤f.origin ∧ ¬Even (f.degree-o.n))

theorem outside_sign (h : Basis o a) (ho : exteriorClass o f) (hx : Admits a x) :
    0≤polarity (upside o f)* (x-f.origin)^(f.degree-o.n) := by
  have hl : f.origin≤o.lo → (f.origin:ℝ)≤x := fun hf =>
    (show (f.origin:ℝ)≤o.lo from by exact_mod_cast hf).trans ((le_of_eq h.model.1).trans hx.1)
  have hu : o.hi≤f.origin → x≤(f.origin:ℝ) := fun hf =>
    hx.2.trans ((le_of_eq h.model.2.symm).trans (by exact_mod_cast hf))
  simp only [polarity,upside,decide_eq_true_eq]
  split
  · rename_i he
    have hn := sub_nonneg.mpr (hu he.1)
    have h₀ := pow_nonneg hn (f.degree-o.n)
    rw [←neg_sub x, (Nat.not_even_iff_odd.mp he.2).neg_pow] at h₀
    simpa using h₀
  rename_i he
  rw [one_mul]
  by_cases hh : Even (f.degree-o.n)
  · exact hh.pow_nonneg _
  have hm : f.origin≤o.lo := ho.resolve_right (fun h₁ => he ⟨h₁.resolve_right hh,hh⟩)
  exact pow_nonneg (sub_nonneg.mpr (hl hm)) _

theorem exterior_response (h : Basis o a) (ho : exteriorClass o f) :
    Response a o.n (fun i x => polarity (upside o f)*power o.n f.degree f.origin i x) := by
  have hv := power_smooth a o.n f.degree f.origin
  refine ⟨⟨fun i hi => continuousOn_const.mul (hv.cont i hi),?_⟩,fun x hx => ?_⟩
  · intro i hi x hx
    convert (hv.der i hi x hx).const_mul (polarity (upside o f)) using 1
    ring
  rw [power,←mul_pow,neg_one_mul,neg_neg,one_pow,one_mul,mul_left_comm]
  exact mul_nonneg (Nat.cast_nonneg _) (outside_sign h ho hx)

theorem exterior_order (h : Basis o a) (ho : exteriorClass o f)
    (ha : Pinned o A x) (hb : Pinned o B y) (hxy : x≤y) :
    polarity (upside o f)*testSum B.points (power o.n f.degree f.origin 0) ≤
      polarity (upside o f)*testSum A.points (power o.n f.degree f.origin 0) := by
  rcases a.valid.eq_or_lt with he|he
  · rw [one_at_collapse he _ A,one_at_collapse he _ B,ha.1,hb.1]
  have hh := sign_diff (exterior_response h ho) he h.length
    (pairing h ha hb) (ordered_inverse h ha hb hxy)
  rw [Moment.diff,test_scale,test_scale] at hh
  exact sub_nonneg.mp hh

end Kasumi.Condition
#print axioms Kasumi.Condition.outside_sign
#print axioms Kasumi.Condition.exterior_response
#print axioms Kasumi.Condition.exterior_order
