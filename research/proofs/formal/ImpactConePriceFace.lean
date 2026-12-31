import ImpactConePriceStrong

/-! Attach the inequality B ≤ u·x as one extra row. The open signs remain on the original variables. -/
noncomputable section
namespace Kasumi.Impact.Cone.Price
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]
variable {A : J → I → K} {b v : I → K} {u d x z : J → K} {t B : K}


def face (A : J → I → K) (u : J → K) (j : J) : Option I → K
  | none => -u j
  | some i => A j i

def level (b : I → K) (B : K) : Option I → K
  | none => -B
  | some i => b i

omit [Fintype I] in
theorem on_face :
    Rows (face A u) (level b B) x ↔ Rows A b x ∧ B ≤ pair u x := by
  have hn : act univ (face A u) x none = -pair u x := by
    rw [pair_swap u]
    simp only [act,face,pair,mul_neg,sum_neg_distrib]
  constructor
  · intro he
    have hh := he none
    rw [hn,level,neg_le_neg_iff] at hh
    exact ⟨fun i => he (some i),hh⟩
  rintro ⟨he,hb⟩ (_|i)
  · rwa [hn,level,neg_le_neg_iff]
  exact he i

omit [Fintype I] in
theorem misses :
    (∀ x, Pattern d x → Rows A b x → pair u x < B) ↔
      ¬ Fits (face A u) (level b B) d := by
  constructor
  · rintro hh ⟨x,hx,he⟩
    obtain ⟨ha,hb⟩ := on_face.mp he
    exact not_le.mpr (hh x hx ha) hb
  exact fun hh x hx he => lt_of_not_ge fun hb => hh ⟨x,hx,on_face.mpr ⟨he,hb⟩⟩

def shifted (A : J → I → K) (u d : J → K) (v : I → K) :=
  ∑ j, d j*(pair v (A j)-u j)

def Charges (A : J → I → K) (b : I → K) (u d : J → K) (B t : K) (v : I → K) :=
  0 ≤ t ∧ (∀ i, 0 ≤ v i) ∧ (∀ j, t*u j ≤ pair v (A j)) ∧
  pair v b ≤ t*B ∧ pair v b - t*B < ∑ j, d j*(pair v (A j)-t*u j)

theorem charge_iff (w : Option I → K) :
    Separator (face A u) (level b B) d w ↔
      Charges A b u d B (w none) (fun i => w (some i)) := by
  have he : (∀ k, 0 ≤ w k) ↔ 0 ≤ w none ∧ ∀ i, 0 ≤ w (some i) :=
    ⟨fun h => ⟨h none,fun i => h (some i)⟩,
      fun h k => by cases k with | none => exact h.1 | some i => exact h.2 i⟩
  have ha (j : J) : pair w (face A u j) =
      pair (fun i => w (some i)) (A j)-w none*u j := by
    simp only [pair,Fintype.sum_option,face,mul_neg,neg_add_eq_sub]
  have hb : pair w (level b B) =
      pair (fun i => w (some i)) b-w none*B := by
    simp only [pair,Fintype.sum_option,level,mul_neg,neg_add_eq_sub]
  simp only [Separator,ha,hb,he,Charges,sub_nonneg,sub_nonpos,and_assoc]

end Kasumi.Impact.Cone.Price
#print axioms Kasumi.Impact.Cone.Price.on_face
#print axioms Kasumi.Impact.Cone.Price.misses
#print axioms Kasumi.Impact.Cone.Price.charge_iff
