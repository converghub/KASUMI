import SimplexOutletError

/-! A certificate can intersect several complete outlet partitions,
including early stops. Its face witnesses may have different internal
denominators. Exact integer cross-products transfer them to one grid. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {F C : Type} {a b D : ℤ}

inductive Partitions (s : Finset F) (E : F → ℤ → ℤ → Prop) : ℤ → ℤ → Prop where
  | together (hs : s.Nonempty) (lo hi : F → ℤ) (h : ∀ f ∈ s, E f (lo f) (hi f)) :
      Partitions s E (∑ f ∈ s, lo f) (∑ f ∈ s, hi f)
  | intersect {i j k l} (h : Partitions s E i j) (g : Partitions s E k l) :
      Partitions s E (max i k) (min j l)

theorem partitions_checked {s : Finset F} {E : F → ℤ → ℤ → Prop} {q : F → ℝ}
    (he : ∀ {f a b}, f ∈ s → E f a b → Enclosed a b D (q f)) (h : Partitions s E a b) :
    Enclosed a b D (∑ f ∈ s, q f) := by
  induction h with
  | together hs lo hi hh => exact sum_enclosed s hs lo hi q (fun f hf => he hf (hh f hf))
  | intersect _ _ ih ig => exact intersect_enclosed ih ig

def FitsDen (a b D i j N : ℤ) := 0 < D ∧ a*N ≤ i*D ∧ j*D ≤ b*N

theorem fits_den {i j N : ℤ} {x : ℝ} (hf : FitsDen a b D i j N) (h : Enclosed i j N x) :
    Enclosed a b D x := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hf.1
  have he := outward_checked h hf.1 hf.1 hf.2.1 hf.2.2
  exact ⟨hd,(div_le_iff₀ hd).mp he.1,(le_div_iff₀ hd).mp he.2⟩

def Evidence2 (Q : Samples C 2) (e : Occurrence C Plane → Labels Plane)
    (w : Occurrence C Plane → ℝ) (D : ℤ) (z : Occurrence C Plane) (a b : ℤ) :=
  (∀ j f, Q.midSpeed z.1 j f f = 0) ∧
    ∃ (U : SpeedData Q z.1) (r : DyadicCoord) (g depth : ℕ) (i j : ℤ),
      r.shift ≤ U.exponent ∧
      decode r = changes (makeGrid Q adj2 det2) planeRule4 w z.1 (e z (some 1)) ∧
      Refined (some 1) lineInts (boostNet (2^g) (outlet2 U (e z) r)) depth i j ∧
      FitsDen a b D i j
        (outletDen 2 depth g 4 (traceDen 2 (Q.exponent z.1) U.exponent))

theorem evidence2 {Q : Samples C 2} (hq : Checked Q mixed2) {z : Occurrence C Plane}
    {e : Occurrence C Plane → Labels Plane} {w : Occurrence C Plane → ℝ}
    (c : C → Coeff Plane) (h : Evidence2 Q e w D z a b) :
    Enclosed a b D (inwardAt (makeGrid Q adj2 det2) planeRule4 (some 1)
      edgeIntegral e w c z) := by
  obtain ⟨hz,U,r,g,depth,i,j,hr,hδ,tree,fit⟩ := h
  exact fits_den fit (adaptive2 hq _ U hz _ _ (c z.1) hr hδ tree)

def Evidence3 (Q : Samples C 3) (e : Occurrence C Space → Labels Space)
    (w : Occurrence C Space → ℝ) (D : ℤ) (z : Occurrence C Space) (a b : ℤ) :=
  (∀ j f, Q.midSpeed z.1 j f f = 0) ∧
    ∃ (U : SpeedData Q z.1) (r : DyadicCoord) (g depth : ℕ) (i j : ℤ),
      r.shift ≤ U.exponent ∧
      decode r = changes (makeGrid Q adj3 det3) spaceRule5 w z.1 (e z (some 2)) ∧
      Refined (some 2) areaInts (boostNet (2^g) (outlet3 U (e z) r)) depth i j ∧
      FitsDen a b D i j
        (outletDen 3 depth g 30 (traceDen 3 (Q.exponent z.1) U.exponent))

theorem evidence3 {Q : Samples C 3} (hq : Checked Q mixed3) {z : Occurrence C Space}
    {e : Occurrence C Space → Labels Space} {w : Occurrence C Space → ℝ}
    (c : C → Coeff Space) (h : Evidence3 Q e w D z a b) :
    Enclosed a b D (inwardAt (makeGrid Q adj3 det3) spaceRule5 (some 2)
      triangleIntegral e w c z) := by
  obtain ⟨hz,U,r,g,depth,i,j,hr,hδ,tree,fit⟩ := h
  exact fits_den fit (adaptive3 hq _ U hz _ _ (c z.1) hr hδ tree)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.partitions_checked
#print axioms Kasumi.Simplex.fits_den
#print axioms Kasumi.Simplex.evidence2
#print axioms Kasumi.Simplex.evidence3
