import SimplexTraceAffine
import SimplexClipArea

/-! The second pair of integrated bounds from parallel translates.
The affine coefficients are the corner values of the inward trace,
multiplied by the degree, then translated by a residual extremum. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {d n p : ℕ}

def clipFace (v : Side (Fin d) → ℤ) (x : Pt (Fin d)) := max 0 (affineFace v x)
def edgeMean (v : Side Plane → ℤ) := clipMean 1 (v none) (v (some 0))
def areaMean (v : Side Space → ℤ) := clipArea (v none) (v (some 0)) (v (some 1))

def Envelopes (f : Side (Fin d)) (h : Row d p → ℤ) (a b : ℤ) :=
  ∀ w ∈ faceRows f p, a ≤ affineDefect h w ∧ affineDefect h w ≤ b

theorem clip_continuous (v : Side (Fin d) → ℤ) : Continuous (clipFace v) := by
  have hp : Poly 1 (affineFace v) := by
    simpa only [affineFace,mul_comm (v _ : ℝ)] using
      poly_sum univ (p := fun f x => (v f : ℝ) * bary f x) (fun f _ => (poly_bary f).scale _)
  exact continuous_const.max (poly_contDiff hp).continuous

theorem edge_mean (v : Side Plane → ℤ) :
    edgeMean v = fact (2-1) * edgeIntegral (clipFace v) := by
  have he (x : ℝ) : clipFace v ![x,0] = max 0 (mixLine (v none) (v (some 0)) x) := by
    unfold clipFace
    congr 1
    simp [affineFace,Fintype.sum_option,Fin.sum_univ_two,bary,coord,slack,mixLine]
    ring
  simp only [edgeMean,edgeIntegral,he,clip_first,show fact (2-1) = 1 by norm_num [fact],one_mul]

theorem area_mean (v : Side Space → ℤ) :
    areaMean v = fact (3-1) * triangleIntegral (clipFace v) := by
  have he (x y : ℝ) : clipFace v ![x,y,0] =
      max 0 (ramp (v none) (v (some 0)) (v (some 1)) x y) := by
    unfold clipFace
    congr 1
    simp [affineFace,Fintype.sum_option,Fin.sum_univ_three,bary,coord,slack,ramp,mixLine]
    ring
  rw [areaMean,← clip_area,show fact (3-1) = 2 by norm_num [fact,Nat.factorial]]
  change _ = 2*(∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x), clipFace v ![x,y,0])
  simp only [he,clipRow]

variable {R : Rule (Fin d) n} {f : Side (Fin d)} {L : Scalar (Fin d) → ℝ}

theorem affine_inward (hL : SideMeasure R f L)
    {h : Row d p → ℤ} (hh : RowSymmetric h) {a b : ℤ} (hb : Envelopes f h a b)
    {s : ℝ} (hs : 0 < s) (q : Scalar (Fin d)) (he : ∀ x, OnFace f x → traceBlend h x = s*q x) :
    L (clipFace (translate h a)) ≤ (p:ℝ)*s*L (negativePart q) ∧
    (p:ℝ)*s*L (negativePart q) ≤ L (clipFace (translate h b)) := by
  let g := fun x => max 0 (-(p:ℝ)*traceBlend h x)
  have hgc : Continuous g :=
    continuous_const.max (continuous_const.mul (poly_contDiff (trace_polynomial h)).continuous)
  have hi : L g = (p:ℝ)*s*L (negativePart q) := by
    rw [← hL.scale]
    apply hL.same
    intro x hx
    have hps : 0 ≤ (p:ℝ)*s := mul_nonneg (Nat.cast_nonneg _) hs.le
    simp only [g,he x hx,negativePart,mul_max_of_nonneg _ _ hps,mul_zero,neg_mul,mul_neg,mul_assoc]
  rw [← hi]
  exact ⟨hL.mono (clip_continuous _) hgc (fun _ hx hf =>
    max_le_max le_rfl (affine_envelope hh hb hx hf).1),
    hL.mono hgc (clip_continuous _) (fun _ hx hf =>
    max_le_max le_rfl (affine_envelope hh hb hx hf).2)⟩

def lowerMean (f : Side (Fin d)) (M : (Side (Fin d) → ℤ) → ℝ)
    (h : Row d p → ℤ) (a : ℤ) :=
  max (netLow f h : ℝ) ((faceRows f p).card * M (translate h a) / p)

def upperMean (f : Side (Fin d)) (M : (Side (Fin d) → ℤ) → ℝ)
    (h : Row d p → ℤ) (b : ℤ) :=
  min (netHigh f h : ℝ) ((faceRows f p).card * M (translate h b) / p)

theorem intersect_bounds [Nonempty (Fin d)] (hL : SideMeasure R f L) (hn : d+2 ≤ n)
    {M : (Side (Fin d) → ℤ) → ℝ} (hm : ∀ v, M v = fact (d-1)*L (clipFace v))
    {h : Row d (d+1) → ℤ} (hh : RowSymmetric h) {a b : ℤ} (hb : Envelopes f h a b)
    {s : ℝ} (hs : 0 < s) (q : Scalar (Fin d)) (he : ∀ x, OnFace f x → traceBlend h x = s*q x) :
    lowerMean f M h a ≤ (faceRows f (d+1)).card * fact (d-1) * s * L (negativePart q) ∧
    (faceRows f (d+1)).card * fact (d-1) * s * L (negativePart q) ≤ upperMean f M h b := by
  have hc := compressed_bounds hL hn hh hs q he
  have hi := affine_inward hL hh hb hs q he
  have h₀ : 0 < ((d+1:ℕ):ℝ) := by positivity
  have h₁ : 0 ≤ ((faceRows f (d+1)).card : ℝ) * fact (d-1) :=
    mul_nonneg (Nat.cast_nonneg _) (fact_pos _).le
  refine ⟨max_le hc.1 ((div_le_iff₀ h₀).mpr ?_),le_min hc.2 ((le_div_iff₀ h₀).mpr ?_)⟩
  · rw [hm]
    exact (by convert mul_le_mul_of_nonneg_left hi.1 h₁ using 1 <;> ring)
  · rw [hm]
    exact (by convert mul_le_mul_of_nonneg_left hi.2 h₁ using 1 <;> ring)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.clip_continuous
#print axioms Kasumi.Simplex.edge_mean
#print axioms Kasumi.Simplex.area_mean
#print axioms Kasumi.Simplex.affine_inward
#print axioms Kasumi.Simplex.intersect_bounds
