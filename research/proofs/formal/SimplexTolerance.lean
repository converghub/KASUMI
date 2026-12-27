import SimplexWeakError
import SimplexEstimate
import SimplexMobility

/-! Independent finite tolerances on the weighted divergence give one
assembled advection tolerance. No exact pressure solve or balanced face
rates are needed for the estimate. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

variable {a m k : ℕ} {G : Grid C (Fin d)} {R : Rule (Fin d) m}
  {A H : C → Word (Fin d) → ℝ} {T : ℝ}
  {t : Occurrence C (Fin d) → ℝ} {c : C → Coeff (Fin d)}

def TableTest (G : Grid C (Fin d)) (R : Rule (Fin d) m) (hm : Fintype.card (Fin d)+1 ≤ m)
    (t : Occurrence C (Fin d) → ℝ) (c : C → Coeff (Fin d))
    (A H : C → Word (Fin d) → ℝ) (T : ℝ) :=
  ∀ i, SymmetricControls (A i) ∧ SymmetricControls (H i) ∧
    (∀ r, blend (A i) (node r) =
      residualTable (restrictRule R hm) (G.metric i) (G.velocity i) (localRates t i)
        (faceRate R (G.metric i) (G.velocity i)) (c i) r) ∧
    (∀ w, Ordered w → |A i w| ≤ T * H i w)

omit [Fintype C] [DecidableEq C] in
theorem controlled_cell [Nonempty (Fin d)] (hg : Valid G) {hm}
    (ht : TableTest G R hm t c A H T) (hH : ∀ i y, G.volume i y = blend (H i) y)
    (i : C) (x : Pt (Fin d)) (hx : Inside x) :
    |divergence (referenceFlow G R t c i) x| ≤ T*G.volume i x := by
  obtain ⟨hA,hB,he,hr⟩ := ht i
  have hs := (table_criterion (hg.geometry i) (hg.predictor i) (restrictRule R hm)
    (localRates t i) (faceRate R (G.metric i) (G.velocity i)) (c i) (A i)).mpr he
  have hd := sampled_expansion (poly_divergence (grid_degree hg R t c i)) (C := A i) hs
  rw [← hd,hH]
  refine blend_ratio hx fun w => ?_
  obtain ⟨v,hv,hord⟩ := ordered_representative w
  have h := hr v hord
  rwa [hA w v hv,hB w v hv] at h

def MassTolerance (G : Grid C (Fin d)) (V : Volume (Fin d) a) (R : Rule (Fin d) m)
    (t : Occurrence C (Fin d) → ℝ) (c : C → Coeff (Fin d)) (T : ℝ) :=
  let v := referenceFlow G R t c
  ∀ p q, ContinuousP2 G p → ContinuousP2 G q →
    (2 * (domainSkew V R G.mate v p q - domainAdvect V v p q))^2 ≤
      T^2 * domainMass V G.volume p * domainMass V G.volume q

theorem tested_tolerance [Nonempty (Fin d)] (hg : Valid G)
    {V : Volume (Fin d) a} (hV : PositiveVolume V) (S : Rule (Fin d) k)
    (ha : Fintype.card (Fin d)+4 ≤ a) (hm : Fintype.card (Fin d)+5 ≤ m)
    (hk : Fintype.card (Fin d)+6 ≤ k) (hs : Signed G.mate t)
    (ht : TableTest G R (by omega) t c A H T) (hH : ∀ i y, G.volume i y = blend (H i) y) :
    MassTolerance G V R t c T := by
  intro p q hp hq
  have hraw := raw_signed hg R S (by omega) (by omega)
  refine domain_mass_bound hV R S (grid_degree hg R t c) hp.1 hq.1 ha hm hk ?_
    (controlled_cell hg ht hH)
  exact fun z hz => ⟨G.link z,hg.links z hz,grid_traces hg R hraw hs c z hz,
    hp.2 z hz,hq.2 z hz⟩

def detTable (Q : Samples C d) (M : Corners (Fin d) ℤ → Word (Fin d) → ℤ) (i : C) :=
  signedControls (M (cornerData Q i)) (2^Q.exponent i) (Q.sign i)

omit [Fintype C] [DecidableEq C] in
theorem detTable_symmetric (Q : Samples C d) (M : Corners (Fin d) ℤ → Word (Fin d) → ℤ)
    (i : C) : SymmetricControls (detTable Q M i) := by
  intro w v hv
  unfold detTable signedControls coefficient
  rw [grouped_invariant _ hv]

omit [Fintype C] [DecidableEq C] in
theorem detTable2 {Q : Samples C 2} (hq : Checked Q mixed2) (i : C) (y : Pt Plane) :
    (makeGrid Q adj2 det2).volume i y = blend (detTable Q mixed2 i) y :=
  signed_blend _ y (det2_integer (domain_quadratic Q i) (by positivity) (exact_corners hq i) y)

omit [Fintype C] [DecidableEq C] in
theorem detTable3 {Q : Samples C 3} (hq : Checked Q mixed3) (i : C) (y : Pt Space) :
    (makeGrid Q adj3 det3).volume i y = blend (detTable Q mixed3 i) y :=
  signed_blend _ y (det3_integer (domain_quadratic Q i) (by positivity) (exact_corners hq i) y)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.controlled_cell
#print axioms Kasumi.Simplex.tested_tolerance
#print axioms Kasumi.Simplex.detTable_symmetric
#print axioms Kasumi.Simplex.detTable2
#print axioms Kasumi.Simplex.detTable3
