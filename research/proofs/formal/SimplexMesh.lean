import SimplexProjection
import SimplexCell
import SimplexChart

/-! A family of polynomial cells, paired faces, free-face mobilities and
a P2 predictor. The links are arbitrary local vertex relabelings. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {C : Type} [Fintype C] [DecidableEq C] {a m k : ℕ}

structure Grid (C I : Type) where
  mate : Pairs C I
  mobility : Occurrence C I → ℝ
  link : Occurrence C I → Labels I
  shape : C → Field I
  metric : C → Tensor I
  volume : C → Scalar I
  sign : C → ℝ
  velocity : C → Field I

structure Valid (G : Grid C I) : Prop where
  graph : Grounded G.mate G.mobility
  geometry : ∀ i, Geometry (G.shape i) (G.metric i) (G.volume i)
  determinant : ∀ i x, Inside x → 0 < G.volume i x
  density : ∀ i, Density (G.shape i) (G.metric i) (G.sign i)
  predictor : ∀ i j, Poly 2 (G.velocity i j)
  links : ∀ z, G.mate z ≠ z → G.link z z.2 = (G.mate z).2
  outward : ∀ z, G.mate z ≠ z → Opposed (G.link z) (G.sign z.1) (G.sign (G.mate z).1)
  locations : ∀ z, G.mate z ≠ z → Contact (G.link z) z.2 (G.shape z.1) (G.shape (G.mate z).1)
  traces : ∀ z, G.mate z ≠ z → Contact (G.link z) z.2 (G.velocity z.1) (G.velocity (G.mate z).1)

def rawRates (G : Grid C I) (R : Rule I m) (z : Occurrence C I) :=
  faceRate R (G.metric z.1) (G.velocity z.1) z.2

def graphRates (G : Grid C I) (R : Rule I m) (p : C → ℝ) :=
  projected G.mate G.mobility (rawRates G R) p

def changes (G : Grid C I) (R : Rule I m) (t : Occurrence C I → ℝ) (i : C) :=
  increment (localRates t i) (faceRate R (G.metric i) (G.velocity i))

def referenceFlow (G : Grid C I) (R : Rule I m) (t : Occurrence C I → ℝ)
    (c : C → Coeff I) (i : C) :=
  updated (applyMatrix (G.metric i) (G.velocity i)) (changes G R t i) (c i)

def physicalFlow (G : Grid C I) (R : Rule I m) (t : Occurrence C I → ℝ)
    (c : C → Coeff I) (i : C) :=
  transport (G.shape i) (G.volume i) (G.velocity i) (changes G R t i) (c i)

def cellFamily (G : Grid C I) (V : Volume I a) (R : Rule I m) (t : Occurrence C I → ℝ)
    (c : C → Coeff I) :=
  ∀ i, Cell (G.shape i) (G.metric i) (G.volume i) (G.velocity i) V R (localRates t i) (c i)

def ContinuousP2 (G : Grid C I) (p : C → Scalar I) :=
  (∀ i, Poly 2 (p i)) ∧
  ∀ z, G.mate z ≠ z → SharedTrace (G.link z) z.2 (p z.1) (p (G.mate z).1)

variable {G : Grid C I} {t : Occurrence C I → ℝ} {c : C → Coeff I}

omit [Fintype C] [DecidableEq C] in
theorem raw_traces (hg : Valid G) (z : Occurrence C I) (h : G.mate z ≠ z) :
    Opposite (G.link z) z.2 (applyMatrix (G.metric z.1) (G.velocity z.1))
      (applyMatrix (G.metric (G.mate z).1) (G.velocity (G.mate z).1)) :=
  fun _ hx => contact_normal (hg.geometry _).shape (hg.geometry _).shape (hg.density _)
    (hg.density _) (hg.outward z h) (hg.locations z h) (hg.traces z h) hx

omit [Fintype C] [DecidableEq C] in
theorem raw_signed [Nonempty I] (hg : Valid G) (R : Rule I m) (S : Rule I k)
    (hm : Fintype.card I+1 ≤ m) (hk : Fintype.card I+2 ≤ k) :
    Signed G.mate (rawRates G R) := by
  intro z h
  unfold rawRates
  rw [← hg.links z h]
  exact match_rates (hg.geometry _) (hg.predictor _) (raw_traces hg z h) R S hm hk

omit [Fintype C] [DecidableEq C] in
theorem cell_family [Nonempty I] (hg : Valid G) (V : Volume I a) (R : Rule I m)
    (ha : Fintype.card I+4 ≤ a) (hm : Fintype.card I+5 ≤ m) (ht : net t = 0) :
    ∃! c, cellFamily G V R t c := by
  have hall (i : C) := cell (hg.geometry i) (hg.determinant i) (hg.predictor i)
    V R ha hm (localRates t i) (congrFun ht i)
  choose c hc using fun i => (hall i).exists
  exact ⟨c,hc,fun d hd => funext fun i => (hall i).unique (hd i) (hc i)⟩

omit [Fintype C] [DecidableEq C] in
theorem grid_traces (hg : Valid G) (R : Rule I m) (hr : Signed G.mate (rawRates G R))
    (ht : Signed G.mate t) (c : C → Coeff I) (z : Occurrence C I) (h : G.mate z ≠ z) :
    Opposite (G.link z) z.2 (referenceFlow G R t c z.1) (referenceFlow G R t c (G.mate z).1) := by
  refine opposite_update (raw_traces hg z h) ?_ _ _
  rw [hg.links z h]
  change t z - rawRates G R z + (t (G.mate z) - rawRates G R (G.mate z)) = 0
  linarith [ht z h,hr z h]

omit [Fintype C] [DecidableEq C] in
theorem grid_degree [Nonempty I] (hg : Valid G) (R : Rule I m)
    (t : Occurrence C I → ℝ) (c : C → Coeff I) (i : C) (j : I) :
    Poly (Fintype.card I+1) (referenceFlow G R t c i j) :=
  poly_updated (poly_pull (hg.geometry i) (hg.predictor i)) _ _ j

omit [Fintype C] [DecidableEq C] in
theorem grid_injective (hg : Valid G) (i : C) : Set.InjOn (point (G.shape i)) (simplexSet I) :=
  injective_convex (hg.geometry i) (simplex_convex _) (fun x hx => (hg.determinant i x hx).ne')

omit [Fintype C] [DecidableEq C] in
theorem grid_physical (hg : Valid G) {V : Volume I a} {R : Rule I m} (hc : cellFamily G V R t c) :
    ∃ U : C → Field I, ∀ i x, Inside x →
      Represents (G.shape i) (physicalFlow G R t c i) (U i) x ∧
        divergence (U i) (point (G.shape i) x) = 0 := by
  choose U hU using fun i => physical_field (hg.geometry i) (hg.determinant i) (hg.predictor i)
    (changes G R t i) (c i)
  refine ⟨U,fun i x hx => ⟨hU i x hx,?_⟩⟩
  rw [← physical_div (hg.geometry i) (hg.determinant i x hx).ne' (hU i x hx)]
  exact ((hc i).2.2.2.1 x hx).2.1

end Kasumi.Simplex

#print axioms Kasumi.Simplex.raw_traces
#print axioms Kasumi.Simplex.raw_signed
#print axioms Kasumi.Simplex.cell_family
#print axioms Kasumi.Simplex.grid_traces
#print axioms Kasumi.Simplex.grid_degree
#print axioms Kasumi.Simplex.grid_injective
#print axioms Kasumi.Simplex.grid_physical
