import SimplexSideIntegral

/-! Lower and upper integrals for backflow. Replacing each Bernstein
coefficient by its inward part bounds the clipped trace pointwise. The
lower estimate follows from nonnegativity and the signed integral.
Both statements use ordinary integrals, even if the flux changes sign. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

open intervalIntegral

variable {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}

def negativePart (p : Scalar I) (x : Pt I) := max 0 (-p x)
def negControls (h : (A → Side I) → ℤ) (w : A → Side I) := max 0 (-h w)
def lowUnits (f : Side I) (h : (A → Side I) → ℤ) := max 0 (-traceUnits f h)
def highUnits (f : Side I) (h : (A → Side I) → ℤ) := traceUnits f (negControls h)

structure SideMeasure (R : Rule I n) (f : Side I) (L : Scalar I → ℝ) : Prop where
  zero : L (fun _ => 0) = 0
  scale : ∀ s p, L (fun x => s * p x) = s * L p
  same : ∀ p q, (∀ x, OnFace f x → p x = q x) → L p = L q
  mono : ∀ {p q}, Continuous p → Continuous q →
    (∀ x, Inside x → OnFace f x → p x ≤ q x) → L p ≤ L q
  moments : ∀ {p}, Poly n p → normalizedFace R f p = fact (2*Fintype.card I) * L p

theorem measure2 : SideMeasure planeRule4 (some 1) edgeIntegral := by
  refine ⟨by simp [edgeIntegral],fun s p => integral_const_mul _ _,?_,
    fun hp hq => edge_mono hp hq,fun hp => edge_exact hp⟩
  intro p q h
  have he (t : ℝ) : p ![t,0] = q ![t,0] := h _ rfl
  simp only [edgeIntegral,he]

theorem measure3 : SideMeasure spaceRule5 (some 2) triangleIntegral := by
  refine ⟨by simp [triangleIntegral,integral2,ySlice,triangleCut],?_,?_,
    fun hp hq => triangle_mono hp hq,fun hp => triangle_exact hp⟩
  · intro s p
    simp only [triangleIntegral,integral2,ySlice,triangleCut,integral_const_mul]
  · intro p q h
    have he (x y : ℝ) : p ![x,y,0] = q ![x,y,0] := h _ rfl
    simp only [triangleIntegral,integral2,ySlice,triangleCut,he]

variable {R : Rule I n} {f : Side I} {L : Scalar I → ℝ}

omit [DecidableEq I] in
theorem side_negative (hL : SideMeasure R f L) (p : Scalar I) :
    L (fun x => -p x) = -L p := by simpa only [neg_one_mul] using hL.scale (-1) p

theorem side_trace [Nonempty I] (hL : SideMeasure R f L) (hn : Fintype.card I + 2 ≤ n)
    (ha : Fintype.card A ≤ Fintype.card I + 1) (h : (A → Side I) → ℤ) :
    fact (2*Fintype.card I) * L (traceBlend h) = (traceUnits f h : ℝ) := by
  rw [← hL.moments (poly_mono (trace_polynomial h) (by omega)),trace_integral R hn ha]

theorem inward_bounds [Nonempty I] (hL : SideMeasure R f L) (hn : Fintype.card I + 2 ≤ n)
    (ha : Fintype.card A ≤ Fintype.card I + 1) (h : (A → Side I) → ℤ) :
    (lowUnits f h : ℝ) ≤ fact (2*Fintype.card I) * L (negativePart (traceBlend h)) ∧
    fact (2*Fintype.card I) * L (negativePart (traceBlend h)) ≤ highUnits f h := by
  have he := (poly_contDiff (trace_polynomial h)).continuous
  have hn' : Continuous (negativePart (traceBlend h)) := continuous_const.max he.neg
  have h₀ := hL.mono (p := fun _ => 0) continuous_const hn' (fun _ _ _ => le_max_left _ _)
  have h₁ := hL.mono he.neg hn' (fun _ _ _ => le_max_right _ _)
  have h₂ := hL.mono hn' (poly_contDiff (trace_polynomial (negControls h))).continuous
    (fun _ hx _ => trace_inward h hx)
  rw [hL.zero] at h₀
  change L (fun x => -traceBlend h x) ≤ _ at h₁
  rw [side_negative hL] at h₁
  rw [lowUnits,highUnits,Int.cast_max,Int.cast_zero,Int.cast_neg,← side_trace hL hn ha,
    ← side_trace hL hn ha,← mul_neg]
  exact ⟨max_le (mul_nonneg (fact_pos _).le h₀) (mul_le_mul_of_nonneg_left h₁ (fact_pos _).le),
    mul_le_mul_of_nonneg_left h₂ (fact_pos _).le⟩

theorem scaled_inward [Nonempty I] (hL : SideMeasure R f L) (hn : Fintype.card I + 2 ≤ n)
    (ha : Fintype.card A ≤ Fintype.card I + 1) (h : (A → Side I) → ℤ)
    {s : ℝ} (hs : 0 < s) (p : Scalar I) (he : ∀ x, OnFace f x → traceBlend h x = s * p x) :
    (lowUnits f h : ℝ) ≤ fact (2*Fintype.card I) * s * L (negativePart p) ∧
    fact (2*Fintype.card I) * s * L (negativePart p) ≤ highUnits f h := by
  have hi := hL.same (negativePart (traceBlend h)) (fun x => s * negativePart p x)
    (fun x hx => by
      simp only [negativePart,he x hx,mul_max_of_nonneg _ _ hs.le,mul_zero,mul_neg])
  rw [mul_assoc,← hL.scale,← hi]
  exact inward_bounds hL hn ha h

end Kasumi.Simplex

#print axioms Kasumi.Simplex.measure2
#print axioms Kasumi.Simplex.measure3
#print axioms Kasumi.Simplex.side_negative
#print axioms Kasumi.Simplex.side_trace
#print axioms Kasumi.Simplex.inward_bounds
#print axioms Kasumi.Simplex.scaled_inward
