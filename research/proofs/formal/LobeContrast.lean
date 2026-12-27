import LobePrimitive

/-! A pair of equal-pressure-moment lists is a dual witness for the smallest possible derivative bound. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Optic.Lobe
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z d e B t : ℝ} {f g : ℕ → ℝ}
variable {r : ℤ}
open Transfer
variable {s w r₀ : ℝ}
variable {v r : ℝ}
open PressureScan
variable {b δ τ R : ℚ}
open Transfer.Compact.Packet
variable (I : Input 0) (R₀ : ℚ)
variable {σ η : ℚ} {o : Ordering}
open Polynomial.Chebyshev
variable {p q : ℝ[X]}

def yard : Range := ⟨2,3,by norm_num,by norm_num⟩
def slide (p : ℝ[X]) := p.comp (X-Polynomial.C 2)

theorem slide_width (h : p.natDegree≤n) : (slide p).natDegree≤n := by
  simpa [slide,natDegree_comp,natDegree_X_sub_C] using h

theorem slide_value (h : p.natDegree≤n) : (slide p).coeff n=p.coeff n := by
  have hw : (slide p).natDegree=p.natDegree := by rw [slide,natDegree_comp,natDegree_X_sub_C,mul_one]
  rcases h.eq_or_lt with he|he
  · rw [←he,coeff_natDegree,←show (slide p).coeff (slide p).natDegree=(slide p).coeff p.natDegree
      from congrArg (slide p).coeff hw,coeff_natDegree,slide,leadingCoeff_comp
        (by rw [natDegree_X_sub_C];decide),leadingCoeff_X_sub_C,one_pow,mul_one]
  rw [coeff_eq_zero_of_natDegree_lt (hw.trans_lt he),coeff_eq_zero_of_natDegree_lt he]

theorem sum_small (X : List ℝ) (g : ℝ → ℝ) (h : ∀ z∈X, |g z|≤B) :
    |testSum X g|≤X.length*B := by
  induction X with
  | nil => simp [testSum]
  | cons z X ih =>
    have ha := ih (fun p hp => h p (List.mem_cons_of_mem z hp))
    change |g z+testSum X g|≤_
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_*B)]
    exact (abs_add_le ..).trans (add_le_add (h _ List.mem_cons_self) ha)

theorem single_row (hg : ∀ x∈Icc (0:ℝ) 1, |p.eval x|≤B) (n : ℕ) (φ : ℝ) :
    |testSum (ringTrain yard n φ).points (fun x => (slide p).eval x)|≤n*B := by
  apply le_trans (sum_small _ _ (B:=B) ?_)
  · rw [ring_count]
  intro z hz
  rw [slide,eval_comp,eval_sub,eval_X,eval_C]
  have ha := (ringTrain yard n φ).valid z hz
  change 2≤z ∧ z≤3 at ha
  exact hg _ ⟨by linarith [ha.1],by linarith [ha.2]⟩

theorem dual (hn : 1≤n) (hp : p.natDegree≤n) (hg : ∀ x∈Icc (0:ℝ) 1, |p.eval x|≤B) :
    |p.coeff n| *amplitude yard n≤n*B+n*B := by
  have hh : Pair n (ringTrain yard n 0) (ringTrain yard n Real.pi) :=
    ⟨ring_count ..,ring_count ..,ring_matches (by omega) _ _⟩
  have ht := (abs_sub ..).trans (add_le_add (single_row hg n 0) (single_row hg n Real.pi))
  rw [test_polynomial hh _ (slide_width hp),abs_mul,slide_value hp,last_ring (by omega)] at ht
  exact ht

end Kasumi.Buried.Moment.Higher.Optic.Lobe
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.slide_width
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.slide_value
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.sum_small
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.single_row
#print axioms Kasumi.Buried.Moment.Higher.Optic.Lobe.dual
