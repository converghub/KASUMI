import InteriorRankEndpoint
import InteriorRankStability

/-! Every compatible family of sorted tuples of coordinate diameter at most twice the noise budget has a single common raw observation. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

variable {S : Set (Fin n)} {v₀ : S → ℝ}

def Edge (S : Set (Fin n)) (d : ℝ) (f g : Fin n → ℝ) :=
  ∀ i∈S, travel f g i≤2*d

def Retains (S : Set (Fin n)) (d : ℝ) :=
  ∀ f g : Fin n → ℝ, Monotone f → Monotone g → Boxed f → Boxed g →
    moments f=moments g → Edge S d f g → ∀ i, travel f g i≤2*d

def Covers (d : ℝ) (f v : Fin n → ℝ) := Boxed f ∧ Boxed v ∧ ∀ i, |f i-v i|≤d

def Reports (d : ℝ) (f : Fin n → ℝ) (v₀ : S → ℝ) :=
  Boxed f ∧ ∀ i : S, |ordered f i.val-v₀ i|≤d

def Compatible (d : ℝ) (w : Fin n → ℝ) (v₀ : S → ℝ) (f : Fin n → ℝ) :=
  Monotone f ∧ moments f=w ∧ Reports d f v₀

theorem measured_ranks (S : Set (Fin n)) (hv : Covers d f v) :
    Reports d f (fun i : S => ordered v i) :=
  ⟨hv.1,fun i => ordered_error hv.2.2 i.val⟩

theorem belongs (h : Reports d f v₀) : Compatible d (moments f) v₀ (ordered f) := by
  refine ⟨ordered_mono _,ordered_moments _,in_order h.1,?_⟩
  rw [ordered_self (ordered_mono _)]
  exact h.2

theorem diameter (h : Compatible d w v₀ f) (h' : Compatible d w v₀ g) :
    Edge S d f g := by
  intro i hi
  have hf := h.2.2.2 ⟨i,hi⟩
  have hg := h'.2.2.2 ⟨i,hi⟩
  rw [ordered_self h.1,abs_le] at hf
  rw [ordered_self h'.1,abs_le] at hg
  rw [travel,abs_le]
  constructor <;> linarith only [hf.1,hf.2,hg.1,hg.2]

theorem midpoint (h : Edge S d f g) (hf : Monotone f) (hg : Monotone g)
    (hx : Boxed f) (hy : Boxed g) :
    ∃ v₀ : S → ℝ, Reports d f v₀ ∧ Reports d g v₀ := by
  refine ⟨fun i => (f i+g i)/2,⟨hx,?_⟩,⟨hy,?_⟩⟩
  all_goals
    intro i
    have hp := h i i.property
    simp only [travel,abs_le] at hp
    simp only [ordered_self hf,ordered_self hg,abs_le]
    constructor <;> linarith only [hp.1,hp.2]

def pixel (D : Set ℝ) (d : ℝ) := max 0 (sSup D-d)

theorem pixel_bound {D : Set ℝ} (hi : D⊆Icc (0:ℝ) 1) (hx : x∈D)
    (hd : 0≤d) (h : ∀ y∈D, |y-x|≤2*d) :
    pixel D d ∈ Icc (0:ℝ) 1 ∧ |x-pixel D d|≤d := by
  have hu : sSup D≤1 := csSup_le ⟨x,hx⟩ (fun y hy => (hi hy).2)
  have hl : x≤sSup D := le_csSup ⟨1,fun y hy => (hi hy).2⟩ hx
  have hh : sSup D≤x+2*d := csSup_le ⟨x,hx⟩ (fun y hy => by
    linarith only [(abs_le.mp (h y hy)).2])
  refine ⟨⟨le_max_left _ _,max_le zero_le_one (by linarith only [hu,hd])⟩,?_⟩
  have he : pixel D d≤x+d := max_le (add_nonneg (hi hx).1 hd) (by linarith only [hh])
  have he' : sSup D-d≤pixel D d := le_max_right _ _
  rw [abs_le]
  constructor <;> linarith only [he,he',hl]

def imitate (d : ℝ) (w : Fin n → ℝ) (v₀ : S → ℝ) (i : Fin n) :=
  pixel {x | ∃ f, Compatible d w v₀ f ∧ f i=x} d

theorem simulate (hd : 0≤d) (hs : Retains S d) (hf : Compatible d w v₀ f) :
    Covers d f (imitate d w v₀) := by
  have hh (i : Fin n) : imitate d w v₀ i ∈ Icc (0:ℝ) 1 ∧ |f i-imitate d w v₀ i|≤d := by
    refine pixel_bound (D:={x | ∃ g, Compatible d w v₀ g ∧ g i=x}) ?_ ⟨f,hf,rfl⟩ hd ?_
    · rintro _ ⟨g,hg,rfl⟩
      exact hg.2.2.1 _
    rintro _ ⟨g,hg,rfl⟩
    exact hs g f hg.1 hf.1 hg.2.2.1 hf.2.2.1 (hg.2.1.trans hf.2.1.symm) (diameter hg hf) i
  exact ⟨hf.2.2.1,fun i => (hh i).1,fun i => (hh i).2⟩

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.measured_ranks
#print axioms Kasumi.InteriorRank.belongs
#print axioms Kasumi.InteriorRank.diameter
#print axioms Kasumi.InteriorRank.midpoint
#print axioms Kasumi.InteriorRank.pixel_bound
#print axioms Kasumi.InteriorRank.simulate
