import InteriorRankReciprocal
import InteriorRankPerturb

/-! A finite rational record for a real pair. Strict sign changes, rather than approximate roots, guarantee the existence of the second row. -/
noncomputable section
namespace Kasumi.InteriorRank
open Polynomial Finset Set Filter Buried Buried.Moment Buried.Extremal
open scoped Polynomial Topology
variable {n m k : ℕ} {i j : Fin n} {x y z a b c d t r : ℝ}
variable {f g v w : Fin n → ℝ} {U V : List ℝ} {P Q : ℝ[X]}

structure Bands (n : ℕ) where
  f : Fin n → ℚ
  lo : Fin n → ℚ
  hi : Fin n → ℚ
  level : ℚ

def castRow (u : Fin n → ℚ) : Fin n → ℝ := fun i => u i

def accepted (B : Bands n) : Bool :=
  decide ((∀ i, 0≤B.f i ∧ B.f i≤1 ∧ 0≤B.lo i ∧ B.lo i<B.hi i ∧ B.hi i≤1 ∧
    (node B.f (B.lo i)-B.level)*(node B.f (B.hi i)-B.level)<0) ∧
    (∀ i j, i<j → B.f i≤B.f j ∧ B.hi i≤B.lo j))

def Fits (B : Bands n) (g : Fin n → ℝ) :=
  Monotone (castRow B.f) ∧ Boxed (castRow B.f) ∧ StrictMono g ∧ Boxed g ∧
  monicRow (castRow B.f)-monicRow g=C (B.level:ℝ) ∧
  ∀ i, g i∈Ioo (B.lo i:ℝ) (B.hi i:ℝ)

theorem node_cast (f : Fin n → ℚ) (t : ℚ) : ((node f t : ℚ) : ℝ)=node (castRow f) (t:ℝ) := by
  simp only [node,castRow,Rat.cast_prod,Rat.cast_sub]

theorem cross (P : ℝ[X]) (h : x<y) (ha : (P.eval x-a)*(P.eval y-a)<0) :
    ∃ z∈Ioo x y, P.eval z=a := by
  rcases lt_or_ge (P.eval x) a with hl|hl
  · have hh : a<P.eval y := by
      by_contra! hh
      exact not_le.mpr ha (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl.le)
        (sub_nonpos.mpr hh))
    exact intermediate_value_Ioo h.le P.continuous.continuousOn ⟨hl,hh⟩
  have ht : P.eval y<a := by
    by_contra! hh
    exact not_le.mpr ha (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh))
  have hh : a<P.eval x := by
    rcases hl.eq_or_lt with he|he
    · rw [he,sub_self,zero_mul] at ha
      exact (lt_irrefl _ ha).elim
    exact he
  exact intermediate_value_Ioo' h.le P.continuous.continuousOn ⟨ht,hh⟩

variable {B : Bands n} {q : ℚ}

theorem accepted_real (h : accepted B=true) (i : Fin n) :
    castRow B.f i∈Icc (0:ℝ) 1 ∧ 0≤(B.lo i:ℝ) ∧ (B.lo i:ℝ)<B.hi i ∧ (B.hi i:ℝ)≤1 ∧
    ((monicRow (castRow B.f)).eval (B.lo i:ℝ)-B.level)*
      ((monicRow (castRow B.f)).eval (B.hi i:ℝ)-B.level)<0 := by
  rw [accepted,decide_eq_true_eq] at h
  have ⟨ha,hb,hc,hd,he,hf⟩ := h.1 i
  rw [←node_eval,←node_eval,←node_cast,←node_cast]
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · exact Rat.cast_nonneg.mpr ha
  · simpa [castRow] using (Rat.cast_le (K:=ℝ)).mpr hb
  · exact Rat.cast_nonneg.mpr hc
  · exact Rat.cast_lt.mpr hd
  · simpa using (Rat.cast_le (K:=ℝ)).mpr he
  simpa only [Rat.cast_mul,Rat.cast_sub] using (Rat.cast_lt_zero (K:=ℝ)).mpr hf

theorem accepted_pair (hn : 0<n) (h : accepted B=true) : ∃ g, Fits B g := by
  have he (i) := accepted_real h i
  have hx (i) := cross _ (he i).2.2.1 (he i).2.2.2.2
  choose g hg using hx
  rw [accepted,decide_eq_true_eq] at h
  have hs : StrictMono g := by
    intro i j hij
    exact (hg i).1.2.trans ((Rat.cast_le.mpr (h.2 i j hij).2).trans_lt (hg j).1.1)
  have ht : Monotone (castRow B.f) := monotone_iff_forall_lt.mpr
    (fun i j hij => Rat.cast_le.mpr (h.2 i j hij).1)
  refine ⟨g,ht,fun i => (he i).1,hs,?_,recover_level hn hs (fun i => (hg i).2),fun i => (hg i).1⟩
  exact fun i => ⟨(he i).2.1.trans (hg i).1.1.le,(hg i).1.2.le.trans (he i).2.2.2.1⟩

theorem fits_moments (h : Fits B g) : moments (castRow B.f)=moments g :=
  level_moments h.2.2.2.2.1

end Kasumi.InteriorRank
#print axioms Kasumi.InteriorRank.node_cast
#print axioms Kasumi.InteriorRank.cross
#print axioms Kasumi.InteriorRank.accepted_real
#print axioms Kasumi.InteriorRank.accepted_pair
#print axioms Kasumi.InteriorRank.fits_moments
