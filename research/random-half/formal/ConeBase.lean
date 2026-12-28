import Lottery
import HardFlows

/-! Antisymmetric reflection of observations across the central section. -/
noncomputable section
namespace Kasumi.Grid

abbrev HalfSite (m : ℕ) := Fin (2*m) × Fin m

def halfMap {m : ℕ} (i : Cell (2*m) (2*m)) : HalfSite m :=
  (i.1, ⟨min i.2.val (2*m-1-i.2.val), by omega⟩)

def mirror {m : ℕ} (r : HalfSite m → ℝ) (i : Cell (2*m) (2*m)) : ℝ :=
  if i.2.val < m then r (halfMap i) else -r (halfMap i)

theorem mirror_total {m : ℕ} (hm : 0 < m) (r : HalfSite m → ℝ) :
    total (slab (2*m) (2*m) m) (mirror r) = ∑ i, r i := by
  unfold total
  refine Finset.sum_bij (fun i _ => halfMap i) (fun _ _ => Finset.mem_univ _)
    ?_ ?_ (fun i hi => if_pos (mem_slab.mp hi))
  · rintro ⟨a,b⟩ hi ⟨c,d⟩ hj heq
    simp only [halfMap,Prod.mk.injEq,Fin.ext_iff] at heq ⊢
    simp only [mem_slab] at hi hj
    exact ⟨heq.1,by omega⟩
  · rintro ⟨a,b⟩ _
    refine ⟨(a,⟨b.val,by omega⟩),mem_slab.mpr b.isLt,?_⟩
    simp only [halfMap,Prod.mk.injEq,Fin.ext_iff]
    exact ⟨True.intro,by omega⟩

end Kasumi.Grid

#print axioms Kasumi.Grid.mirror_total
