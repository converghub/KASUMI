import SimplexMesh

/-! Single statement for the exact coupled graph and cell correction,
including the assembled advection operator and a physical field for
each whole closed element. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

variable {C : Type} [Fintype C] [DecidableEq C] {a m k : ℕ}

abbrev Solution (C I : Type) [Fintype I] := (C → ℝ) × (C → Coeff I)

structure Solved (G : Grid C I) (V : Volume I a) (R : Rule I m)
    (s : Solution C I) : Prop where
  feasible : Feasible G.mate G.mobility (rawRates G R) (graphRates G R s.1)
  best : ∀ t, Feasible G.mate G.mobility (rawRates G R) t →
    effort G.mate G.mobility (graphRates G R s.1 - rawRates G R) ≤
      effort G.mate G.mobility (t - rawRates G R) ∧
    (effort G.mate G.mobility (t - rawRates G R) ≤
      effort G.mate G.mobility (graphRates G R s.1 - rawRates G R) ↔ t = graphRates G R s.1)
  injective : ∀ i, Set.InjOn (point (G.shape i)) (simplexSet I)
  cells : cellFamily G V R (graphRates G R s.1) s.2
  physical : ∃ U : C → Field I, ∀ i x, Inside x →
    Represents (G.shape i) (physicalFlow G R (graphRates G R s.1) s.2 i) (U i) x ∧
      divergence (U i) (point (G.shape i) x) = 0
  interior : ∀ z, G.mate z ≠ z →
    Opposite (G.link z) z.2 (referenceFlow G R (graphRates G R s.1) s.2 z.1)
      (referenceFlow G R (graphRates G R s.1) s.2 (G.mate z).1)
  consistent : ∀ p q, ContinuousP2 G p → ContinuousP2 G q →
    let v := referenceFlow G R (graphRates G R s.1) s.2
    domainSkew V R G.mate v p q = domainAdvect V v p q

theorem solution [Nonempty I] {G : Grid C I} (hg : Valid G)
    (V : Volume I a) (R : Rule I m) (S : Rule I k)
    (ha : Fintype.card I+4 ≤ a) (hm : Fintype.card I+5 ≤ m) (hk : Fintype.card I+6 ≤ k) :
    ∃! s, Solved G V R s := by
  have hr := raw_signed hg R S (by omega) (by omega)
  obtain ⟨p,hp,hpu⟩ := project_exists hg.graph (rawRates G R)
  obtain ⟨c,hc,hcu⟩ := cell_family hg V R ha hm hp
  have ht := projected_feasible hg.graph hr hp
  have hi := grid_traces hg R hr ht.1 c
  refine ⟨⟨p,c⟩,⟨ht,fun _ h => closest_projection hg.graph hr hp h,grid_injective hg,hc,
    grid_physical hg hc,hi,?_⟩,?_⟩
  · intro r t hR hT
    refine assembled_consistency V R S ha hm hk (grid_degree hg R _ c) hR.1 hT.1 ?_
      (fun i => (hc i).2.2.1)
    exact fun z hz => ⟨G.link z,hg.links z hz,hi z hz,hR.2 z hz,hT.2 z hz⟩
  · rintro ⟨q,d⟩ h
    have he : q = p := hpu _ h.feasible.2.1
    subst q
    exact Prod.ext rfl (hcu d h.cells)

end Kasumi.Simplex

#print axioms Kasumi.Simplex.solution
