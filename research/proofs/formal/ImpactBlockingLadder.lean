import ImpactBlockingRemoved
import ImpactSurdBounds

/-! Two exact experiments sharing the same compressive jump. Removing a
designated auxiliary site permits an energy gap 2.02. All tests below use
the fixed hidden state of specific volume ten and entropy zero. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Removal
open Quadratic Set Receipt

open Robust

def left : Receipt.Row := ⟨220,0,-500,2,20⟩
def right : Receipt.Row := ⟨20,40,600,20,40⟩
def common : List Receipt.Row :=
  [left,right,⟨32,0,-102,16,20⟩,⟨14,-6,8,22,18⟩,⟨14,6,128,22,22⟩,
    ⟨23,-9,-108,18,14⟩,⟨23,9,72,18,26⟩]

def lo : Fin 6 → Trial :=
  ![⟨100,-112,1020,1000⟩,⟨100,-112,990,1030⟩,⟨100,-112,990,970⟩,
    ⟨100,-90,1000,1000⟩,⟨100,-90,1000,1000⟩,⟨100,-90,1000,1000⟩]

def offset (x y : Trial) : Quote :=
  ((prices y).1/2-(prices x).1/2,(prices y).2/2-(prices x).2/2)

def box : Set Quote := {z | |z.1| ≤ 1/4 ∧ |z.2| ≤ 1/4}
def vertical : Set Quote := {z | z.1 = 0}

theorem common_report {x y : Trial} {N : Set Quote}
    (h : offset x y ∈ N ∧ offset y x ∈ N) :
    ∃ z ∈ N, ∃ w ∈ N, prices x + z = prices y + w := by
  refine ⟨_,h.1,_,h.2,?_⟩
  ext <;> simp only [Prod.fst_add,Prod.snd_add,offset] <;> ring

theorem box_nonempty : (0 : Quote) ∈ box := by norm_num [box]

theorem box_convex : Convex ℝ box := by
  intro x hx y hy a b ha hb hab
  have hh {u v : ℝ} (h1 : |u| ≤ 1/4) (h2 : |v| ≤ 1/4) : |a*u+b*v| ≤ 1/4 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)).trans
      (by rw [← add_mul,hab,one_mul])
  exact ⟨hh hx.1 hy.1,hh hx.2 hy.2⟩

theorem scalar_nonempty : (0 : Quote) ∈ vertical := rfl

theorem scalar_convex : Convex ℝ vertical := by
  intro x hx y hy a b _ _ _
  change a*x.1+b*y.1 = 0
  change x.1 = 0 at hx
  change y.1 = 0 at hy
  simp [hx,hy]

theorem necessary {ι : Type*} {A : ι → Reading} {l r : ι} {N : Set Quote} {B : ℝ}
    (h0 : (0 : Quote) ∈ N)
    (h : ∀ B, (∃ g, HeatRisk 1 0 0 A l r g B) ↔ 1 ≤ B)
    (hg : ∃ g, NoisyHeat 1 0 0 A l r N g B) : 1 ≤ B := by
  obtain ⟨g,hg⟩ := hg
  apply (h B).mp
  exact ⟨g,fun F hF hr => by simpa only [add_zero] using hg F hF hr 0 h0⟩

theorem exact_box {ι : Type*} {A : ι → Reading} {l r : ι} {N : Set Quote}
    (h0 : (0 : Quote) ∈ N)
    (h : ∀ B, (∃ g, HeatRisk 1 0 0 A l r g B) ↔ 1 ≤ B)
    {g : Quote → ℝ} (hg : NoisyHeat 1 0 0 A l r N g 1) (B : ℝ) :
    (∃ f, NoisyHeat 1 0 0 A l r N f B) ↔ 1 ≤ B :=
  ⟨necessary h0 h,fun he => ⟨g,fun F hF hr z hz => (hg F hF hr z hz).trans he⟩⟩

end Kasumi.Impact.Envelope.Blocking.Removal
#print axioms Kasumi.Impact.Envelope.Blocking.Removal.common_report
#print axioms Kasumi.Impact.Envelope.Blocking.Removal.box_nonempty
#print axioms Kasumi.Impact.Envelope.Blocking.Removal.box_convex
#print axioms Kasumi.Impact.Envelope.Blocking.Removal.scalar_nonempty
#print axioms Kasumi.Impact.Envelope.Blocking.Removal.scalar_convex
#print axioms Kasumi.Impact.Envelope.Blocking.Removal.necessary
#print axioms Kasumi.Impact.Envelope.Blocking.Removal.exact_box
