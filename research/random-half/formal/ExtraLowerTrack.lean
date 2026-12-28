import LargeLowerTorus

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
namespace Track
variable {I A : Type} [DecidableEq I]
  {go : I → A → I} {f : I → A → ℝ} {x y : I} {P : List A} {D : ℝ}

def finish (go : I → A → I) (x : I) : List A → I
  | [] => x
  | d :: L => finish go (go x d) L

def value (go : I → A → I) (f : I → A → ℝ) (x : I) : List A → ℝ
  | [] => 0
  | d :: L => f x d + value go f (go x d) L

def seen (go : I → A → I) (x : I) : List A → Finset I
  | [] => ∅
  | d :: L => insert x (seen go (go x d) L)

/-- The initial vertices of the successive steps are distinct.
The endpoint may coincide with an earlier vertex. -/
def fresh (go : I → A → I) (x : I) : List A → Prop
  | [] => True
  | d :: L => x ∉ seen go (go x d) L ∧ fresh go (go x d) L

omit [DecidableEq I] in
theorem value_append (go : I → A → I) (f : I → A → ℝ) (x : I) (B C : List A) :
    value go f x (B++C) = value go f x B + value go f (finish go x B) C := by
  induction B generalizing x with
  | nil => simp [value,finish]
  | cons d B ih =>
    simp only [List.cons_append,value,ih,finish,add_assoc]

theorem visit (fr : fresh go x P) (hy : y ∈ seen go x P) :
    ∃ B C, P = B++C ∧ finish go x B = y ∧ fresh go x B ∧ fresh go y C ∧ y ∉ seen go x B := by
  induction P generalizing x with
  | nil => simp [seen] at hy
  | cons d P ih =>
    by_cases hx : x=y
    · subst y
      exact ⟨[],d::P,rfl,rfl,trivial,fr,by simp [seen]⟩
    rw [fresh] at fr
    rw [seen,mem_insert] at hy
    obtain ⟨B,C,hP,hB,hf,hg,hn⟩ := ih fr.2 (hy.resolve_left (Ne.symm hx))
    have hs (i : I) (L M : List A) : seen go i L ⊆ seen go i (L++M) := by
      induction L generalizing i with
      | nil => simp [seen]
      | cons a L h => simpa only [seen,List.cons_append] using insert_subset_insert i (h (go i a))
    refine ⟨d::B,C,by simp [hP],hB,⟨?_,hf⟩,hg,?_⟩
    · rw [hP] at fr
      exact fun he => fr.1 (hs _ B C he)
    rw [seen,mem_insert]
    exact not_or.mpr ⟨Ne.symm hx,hn⟩

theorem sum_bound [Fintype I] {c : I → ℝ} (hn : ∀ i, 0 ≤ c i)
    (hc : ∀ i d, f i d ≤ c i) (fr : fresh go x P) :
    value go f x P ≤ ∑ i, c i := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=seen go x P)
    (subset_univ _) (fun i _ _ => hn i))
  induction P generalizing x with
  | nil => simp [seen,value]
  | cons d P ih =>
    rw [fresh] at fr
    rw [seen,value,sum_insert fr.1]
    exact add_le_add (hc x d) (ih fr.2)

/-- Erasing a return to the old initial vertex preserves an upper bound
for the weight of an extension by one step. -/
theorem extend
    (hc : ∀ z Q, fresh go z Q → finish go z Q = z → value go f z Q ≤ 0)
    (d : A) (fr : fresh go (go x d) P) :
    ∃ Q, fresh go x Q ∧ f x d + value go f (go x d) P ≤ value go f x Q := by
  by_cases h : x ∈ seen go (go x d) P
  · obtain ⟨B,C,hP,he,hf,hg,hn⟩ := visit fr h
    have hh := hc x (d::B) ⟨hn,hf⟩ he
    rw [value] at hh
    refine ⟨C,hg,?_⟩
    rw [hP,value_append,he]
    linarith only [hh]
  exact ⟨d::P,⟨h,fr⟩,le_rfl⟩

theorem potential (hc : ∀ z Q, fresh go z Q → finish go z Q = z → value go f z Q ≤ 0)
    (hb : ∀ z Q, fresh go z Q → value go f z Q ≤ 2*D) :
    ∃ ψ : I → ℝ, (∀ z, |ψ z| ≤ D) ∧ ∀ z d, f z d + ψ (go z d) ≤ ψ z := by
  let S (z : I) : Set ℝ := {u | ∃ Q, fresh go z Q ∧ value go f z Q = u}
  have hz (z : I) : 0 ∈ S z := ⟨[],trivial,rfl⟩
  have h0 (z : I) : (S z).Nonempty := ⟨0,hz z⟩
  have h1 (z : I) : ∀ u ∈ S z, u ≤ 2*D := by
    rintro u ⟨Q,hQ,rfl⟩
    exact hb z Q hQ
  have h2 (z : I) : BddAbove (S z) := ⟨2*D,h1 z⟩
  refine ⟨fun z => sSup (S z)-D,?_,?_⟩
  · intro z
    dsimp only
    rw [abs_le]
    constructor <;> linarith only [le_csSup (h2 z) (hz z),csSup_le (h0 z) (h1 z)]
  intro z d
  have he : sSup (S (go z d)) ≤ sSup (S z) - f z d := by
    apply csSup_le (h0 _)
    rintro u ⟨Q,hQ,rfl⟩
    obtain ⟨B,hB,hv⟩ := extend hc d hQ
    have hh : value go f z B ≤ sSup (S z) := le_csSup (h2 z) ⟨B,hB,rfl⟩
    linarith only [hv,hh]
  dsimp only
  linarith only [he]

omit [DecidableEq I] in
theorem value_sub (go : I → A → I) (f u : I → A → ℝ) (x : I) (L : List A) :
    value go (fun z d => f z d-u z d) x L = value go f x L-value go u x L := by
  induction L generalizing x with
  | nil => simp [value]
  | cons d L ih =>
    rw [value,value,value,ih]
    ring

end Track

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Track.visit
#print axioms Kasumi.Grid.Extra.Track.sum_bound
#print axioms Kasumi.Grid.Extra.Track.extend
#print axioms Kasumi.Grid.Extra.Track.potential
