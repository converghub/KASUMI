import InteriorRankDecision

/-! A pair criterion for output boxes, including infinitely many coordinates and input-dependent asymmetric intervals. No compactness or continuity of the target is needed. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

variable {S : Set (Fin n)} {v₀ : S → ℝ} {ι : Type*} {L H : (Fin n → ℝ) → ι → ℝ}

def Window (L H : (Fin n → ℝ) → ι → ℝ) (f : Fin n → ℝ) (z : ι → ℝ) :=
  ∀ k, z k∈Icc (L (ordered f) k) (H (ordered f) k)

def Overlap (S : Set (Fin n)) (d : ℝ) (L H : (Fin n → ℝ) → ι → ℝ) :=
  ∀ f g : Fin n → ℝ, Monotone f → Monotone g → Boxed f → Boxed g →
    moments f=moments g → Edge S d f g → ∀ k, L f k≤H g k

def commonLower (L : (Fin n → ℝ) → ι → ℝ) (d : ℝ) (w : Fin n → ℝ) (v₀ : S → ℝ) (k : ι) :=
  sSup {z | ∃ f, Compatible d w v₀ f ∧ L f k=z}

theorem overlap_bound (h : Overlap S d L H) (hf : Compatible d w v₀ f)
    (hg : Compatible d w v₀ g) (k : ι) : L f k≤H g k :=
  h f g hf.1 hg.1 hf.2.2.1 hg.2.2.1 (hf.2.1.trans hg.2.1.symm) (diameter hf hg) k

theorem in_window (h : Overlap S d L H) (hv : Reports d f v₀) :
    Window L H f (commonLower L d (moments f) v₀) := by
  intro k
  have hf := belongs hv
  let D := {z | ∃ g, Compatible d (moments f) v₀ g ∧ L g k=z}
  have hl : L (ordered f) k ∈ D := ⟨_,hf,rfl⟩
  have hu : ∀ z∈D, z≤H (ordered f) k := by
    rintro _ ⟨g,hg,rfl⟩
    exact overlap_bound h hg hf k
  exact ⟨le_csSup ⟨_,hu⟩ hl,csSup_le ⟨_,hl⟩ hu⟩

theorem window_symm : SymmetricGoal (Window L H) := by
  intro f g hp z h
  rw [Window,←ordered_perm hp]
  exact h

theorem box_criterion : Reduced S d (Window L H) ↔ Overlap S d L H := by
  refine ⟨?_,fun h => ⟨commonLower L d,fun _ _ hv => in_window h hv⟩⟩
  rintro ⟨G,hG⟩ f g hf hg hx hy hm he k
  obtain ⟨v₀,h₁,h₂⟩ := midpoint he hf hg hx hy
  have hu := (hG f v₀ h₁ k).1
  have hv := (hG g v₀ h₂ k).2
  rw [ordered_self hf,hm] at hu
  rw [ordered_self hg] at hv
  exact hu.trans hv

theorem raw_box (hd : 0≤d) (hs : Retains S d) : Raw d (Window L H) ↔ Overlap S d L H :=
  (decision hd hs window_symm).trans box_criterion

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.overlap_bound
#print axioms Kasumi.InteriorRank.in_window
#print axioms Kasumi.InteriorRank.window_symm
#print axioms Kasumi.InteriorRank.box_criterion
#print axioms Kasumi.InteriorRank.raw_box
