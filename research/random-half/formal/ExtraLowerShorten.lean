import ExtraLowerTrack

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
namespace Track
variable {I A : Type} [DecidableEq I] {go : I → A → I} {f g : I → A → ℝ}
  {x y : I} {P Q L : List A} {n : ℕ} {B D : ℝ} {c : I → ℝ}


omit [DecidableEq I] in
theorem finish_append (go : I → A → I) (x : I) (P Q : List A) :
    finish go x (P++Q) = finish go (finish go x P) Q := by
  induction P generalizing x with
  | nil => simp [finish]
  | cons d P ih => simp only [List.cons_append,finish,ih]

theorem seen_split (h : y ∈ seen go x P) :
    ∃ U V, P = U++V ∧ finish go x U = y ∧ V ≠ [] := by
  induction P generalizing x with
  | nil => simp [seen] at h
  | cons d P ih =>
    rw [seen,mem_insert] at h
    rcases h with rfl|h
    · exact ⟨[],d::P,rfl,rfl,by simp⟩
    obtain ⟨U,V,hU,hx,hv⟩ := ih h
    exact ⟨d::U,V,by simp [hU],hx,hv⟩

theorem repeat_split (h : ¬ fresh go x P) :
    ∃ U W V, P = U++W++V ∧ finish go (finish go x U) W = finish go x U ∧ W ≠ [] ∧ V ≠ [] := by
  induction P generalizing x with
  | nil => simp [fresh] at h
  | cons d P ih =>
    by_cases hm : x ∈ seen go (go x d) P
    · obtain ⟨U,V,hU,hx,hv⟩ := seen_split hm
      exact ⟨[],d::U,V,by simp [hU],hx,by simp,hv⟩
    obtain ⟨U,W,V,hU,hx,hw,hv⟩ := ih (fun hv => h ⟨hm,hv⟩)
    exact ⟨d::U,W,V,by simp [hU],hx,hw,hv⟩

def Best (go : I → A → I) (f : I → A → ℝ) (x : I) (P : List A) :=
  ∀ Q : List A, Q.length < P.length → finish go x Q = finish go x P →
    value go f x Q < value go f x P

omit [DecidableEq I] in
theorem Best.front (hp : Best go f x (P++Q)) : Best go f x P := by
  intro L hL he
  have h := hp (L++Q) (by simp [hL]) (by simp only [finish_append,he])
  rw [value_append,value_append,he] at h
  exact lt_of_add_lt_add_right h

omit [DecidableEq I] in
theorem Best.back (hp : Best go f x (P++Q)) : Best go f (finish go x P) Q := by
  intro L hL he
  have h := hp (P++L) (by simp [hL]) (by simp only [finish_append,he])
  rw [value_append,value_append] at h
  exact lt_of_add_lt_add_left h

theorem Best.clean (hb : Best go f x P)
    (hc : ∀ y L, L.length < P.length → finish go y L = y → value go f y L ≤ 0) :
    fresh go x P := by
  by_contra hf
  obtain ⟨U,W,V,rfl,he,hw,hv⟩ := repeat_split hf
  have hW := List.length_pos_of_ne_nil hw
  have hV := List.length_pos_of_ne_nil hv
  have h := hb (U++V) (by simp only [List.length_append]; omega)
    (by simp only [finish_append,he])
  have ht := hc _ W (by simp only [List.length_append]; omega) he
  simp only [value_append,finish_append,he] at h
  linarith only [ht,h]

omit [DecidableEq I] in
theorem least_walk (P : I → List A → Prop) (h : ∃ x L, P x L) :
    ∃ x L, P x L ∧ ∀ y U, U.length < L.length → ¬ P y U := by
  classical
  have hn : ∃ n : ℕ, ∃ x L, P x L ∧ L.length = n := by
    obtain ⟨x,L,hL⟩ := h
    exact ⟨_,x,L,hL,rfl⟩
  obtain ⟨x,L,hL,he⟩ := Nat.find_spec hn
  refine ⟨x,L,hL,?_⟩
  intro y U ht hu
  exact (Nat.find_min hn (ht.trans_eq he)) ⟨y,U,hu,rfl⟩

end Track

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Track.Best.clean
#print axioms Kasumi.Grid.Extra.Track.least_walk
