import SimplexSplitMass

/-! A finite proof tree for the outlet integral. A leaf may use the
plain control bounds or their intersection with the two affine means.
Cuts, integral rescaling, outward rounding and interval intersection
can be applied in any order. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {d n : ℕ}

inductive Bounds (f : Side (Fin d)) (M : (Side (Fin d) → ℤ) → ℝ) :
    (Row d (d+1) → ℤ) → ℝ → ℝ → Prop where
  | coarse (h) : Bounds f M h (netLow f h) (netHigh f h)
  | affine {h a b} (hb : Envelopes f h a b) :
      Bounds f M h (lowerMean f M h a) (upperMean f M h b)
  | cut {i j r u h a b c e} (hi : i ≠ f) (hj : j ≠ f) (hne : i ≠ j)
      (hr : 0 < r) (hu : 0 < u)
      (left : Bounds f M (childNet i j r u h) a b)
      (right : Bounds f M (childNet j i u r h) c e) :
      Bounds f M h ((a+c)/splitDen (d+1) r u) ((b+e)/splitDen (d+1) r u)
  | rescale {k h a b} (hk : 0 < k) (sub : Bounds f M (boostNet k h) a b) :
      Bounds f M h (a/k) (b/k)
  | outward {a b c e h} (sub : Bounds f M h a b) (hl : c ≤ a) (hu : b ≤ e) :
      Bounds f M h c e
  | intersect {a b c e h} (s : Bounds f M h a b) (t : Bounds f M h c e) :
      Bounds f M h (max a c) (min b e)

variable [Nonempty (Fin d)] {R : Rule (Fin d) n} {f : Side (Fin d)}
  {L : Scalar (Fin d) → ℝ} {M : (Side (Fin d) → ℤ) → ℝ}
  {h : Row d (d+1) → ℤ} {a b : ℝ}

theorem bounds_valid (hL : SideMeasure R f L) (hn : d+2 ≤ n)
    (hm : ∀ v, M v = fact (d-1)*L (clipFace v))
    (hc : ∀ {i j}, i ≠ f → j ≠ f → i ≠ j → DividesFace L i j)
    (pass : Bounds f M h a b) (hh : RowSymmetric h) :
    a ≤ reverseMass L f h ∧ reverseMass L f h ≤ b := by
  induction pass with
  | coarse h =>
    simpa only [reverseMass,rowMeasure,mul_one] using
      compressed_bounds hL hn hh one_pos (traceBlend h) (fun _ _ => (one_mul _).symm)
  | @affine h a b hb =>
    simpa only [reverseMass,rowMeasure,mul_one] using
      intersect_bounds hL hn hm hh hb one_pos (traceBlend h) (fun _ _ => (one_mul _).symm)
  | @cut i j r u h a b c e hi hj hne hr hu _ _ il ir =>
    obtain ⟨la,lb⟩ := il (child_symmetric _ _ _ _ hh)
    obtain ⟨ra,rb⟩ := ir (child_symmetric _ _ _ _ hh)
    rw [split_mass hL (hc hi hj hne) hr hu h]
    have hz := (splitDen_positive (d+1) hr hu).le
    exact ⟨div_le_div_of_nonneg_right (add_le_add la ra) hz,
      div_le_div_of_nonneg_right (add_le_add lb rb) hz⟩
  | @rescale k h a b hk _ ih =>
    obtain ⟨ha,hb⟩ := ih (boost_symmetric k hh)
    rw [boost_mass hL h hk]
    have hz : 0 ≤ (k:ℝ) := by exact_mod_cast hk.le
    exact ⟨div_le_div_of_nonneg_right ha hz,div_le_div_of_nonneg_right hb hz⟩
  | outward _ hl hu ih => exact ⟨hl.trans (ih hh).1,(ih hh).2.trans hu⟩
  | intersect _ _ ih it =>
    exact ⟨max_le (ih hh).1 (it hh).1,le_min (ih hh).2 (it hh).2⟩

theorem bounds_scaled (hL : SideMeasure R f L) (hn : d+2 ≤ n)
    (hm : ∀ v, M v = fact (d-1)*L (clipFace v))
    (hc : ∀ {i j}, i ≠ f → j ≠ f → i ≠ j → DividesFace L i j)
    (pass : Bounds f M h a b) (hh : RowSymmetric h)
    {s : ℝ} (hs : 0 < s) (q : Scalar (Fin d)) (he : ∀ x, OnFace f x → traceBlend h x = s*q x) :
    a ≤ rowMeasure f (d+1) * s * L (negativePart q) ∧
      rowMeasure f (d+1) * s * L (negativePart q) ≤ b := by
  rw [← mass_conversion hL hs q he]
  exact bounds_valid hL hn hm hc pass hh

end Kasumi.Simplex

#print axioms Kasumi.Simplex.bounds_valid
#print axioms Kasumi.Simplex.bounds_scaled
