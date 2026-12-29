import ImpactQuadraticFilter

/-! A finite list containing exactly the two endpoint triples for a nonempty valid experiment. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Quadratic
open Filter Set
open scoped Topology RealInnerProductSpace

variable {ι : Type*} {Z : ι → Row} {w : Weights ι} {u v t : ℝ} {r s : Quote}


open Classical
def selected (Z : ι → Row) (p : Triple ι) :=
  ((candidates (Z p.1) (Z p.2.1) (Z p.2.2)).filter (test Z p)).image
    fun u => (u,gradient Z p u)

variable [Fintype ι]

def enumerate (Z : ι → Row) := Finset.univ.biUnion (selected Z)

theorem search_iff (ht : 0 < t) (hz : Curvature t Z) (ha : Strict Z v) :
    (u,r) ∈ enumerate Z ↔ Boundary Z u r := by
  constructor
  · intro hx
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact test_correct ht.le hz (Finset.mem_filter.mp hq).2
  intro hx
  obtain ⟨p,hm,hp,hr⟩ := test_complete ht hz ha hx
  exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,
    Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hm,hp⟩,Prod.ext rfl hr⟩⟩

theorem candidates_count (ι : Type*) [Fintype ι] :
    Fintype.card (Triple (Side ι) × Bool) = (2*Fintype.card ι+2)^3 * 2 := by
  simp [Triple,Side]
  ring

theorem search_size (Z : ι → Row) :
    (enumerate Z).card ≤ Fintype.card ι^3 * 2 := by
  have hb (p : Triple ι) : (selected Z p).card ≤ 2 :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (at_most_two _ _ _))
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (fun p _ => hb p)).trans
  simp [Triple]
  exact le_of_eq (by ring)

end Kasumi.Impact.Envelope.Quadratic
#print axioms Kasumi.Impact.Envelope.Quadratic.search_iff
#print axioms Kasumi.Impact.Envelope.Quadratic.candidates_count
#print axioms Kasumi.Impact.Envelope.Quadratic.search_size
