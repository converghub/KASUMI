import ConditionExtrema

/-! Exact interval subdivision without a monotonicity hypothesis. An infinite descending unresolved path would focus at a single point, contradicting eventual local resolution. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {J K : Box ℚ} {l u : ℝ} {B : ℕ → Box ℚ} {right : Bool}

def part (I : Box ℚ) (right : Bool) : Box ℚ :=
  if right then (mid I,I.2) else (I.1,mid I)

def Child (L : System n) (S : List Band) (J I : Box ℚ) :=
  I.1≤I.2 ∧ inspect L S I=none ∧ ∃ b, J=part I b

theorem divides (h : I.1≤I.2) (b : Bool) :
    I.1≤(part I b).1 ∧ (part I b).1≤(part I b).2 ∧ (part I b).2≤I.2 ∧
    width (part I b)=width I/2 := by
  cases b <;> simp only [part,mid,width,Bool.false_eq_true,if_false,if_true]
    <;> repeat' first | constructor | linarith

theorem chain_focus (h : ∀ i, Child L S (B (i+1)) (B i)) : ∃ z, Focus B z := by
  have h₀ (i : ℕ) := (h i).1
  have ht (i : ℕ) : (B i).1≤(B (i+1)).1 ∧ (B (i+1)).2≤(B i).2 ∧
      width (B (i+1))=width (B i)/2 := by
    obtain ⟨b,hb⟩ := (h i).2.2
    rw [hb]; exact ⟨(divides (h₀ i) b).1,(divides (h₀ i) b).2.2⟩
  have hl : Monotone (fun i => (B i).1) := monotone_nat_of_le_succ fun i => (ht i).1
  have hu : Antitone (fun i => (B i).2) := antitone_nat_of_succ_le fun i => (ht i).2.1
  let f (i : ℕ) := ((B i).1:ℝ)
  have hb (i : ℕ) : ∀ x∈Set.range f, x≤(B i).2 := by
    rintro x ⟨k,rfl⟩
    have hv : (B k).1≤(B i).2 := by
      rcases le_total k i with hki|hik
      · exact (hl hki).trans (h₀ i)
      exact (h₀ k).trans (hu hik)
    unfold f
    exact_mod_cast hv
  refine ⟨sSup (Set.range f),?_,?_⟩
  · intro k
    exact ⟨le_csSup ⟨_,hb 0⟩ (Set.mem_range_self (f:=f) k),
      csSup_le (Set.range_nonempty _) (hb k)⟩
  intro δ hδ
  have hn (k : ℕ) : (width (B k):ℝ)=(width (B 0):ℝ)/2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [(ht k).2.2,Rat.cast_div,Rat.cast_ofNat,ih,pow_succ]
      ring
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).const_div_atTop
    (width (B 0):ℝ)).eventually_lt_const hδ] with i hi
  exact (hn i).trans_lt hi

theorem child_wf (L : System n) (S : List Band) : WellFounded (Child L S) := by
  refine WellFounded.wellFounded_iff_no_descending_seq.mpr ⟨?_⟩
  rintro ⟨B,h⟩
  obtain ⟨z,hz⟩ := chain_focus h
  obtain ⟨k,hk⟩ := (success L S hz).exists
  rw [(h k).2.1] at hk
  contradiction

end Kasumi.Condition
#print axioms Kasumi.Condition.divides
#print axioms Kasumi.Condition.chain_focus
#print axioms Kasumi.Condition.child_wf
