import WindowHall

/-! Pass between list counts and labeled indices, without identifying equal values. -/
namespace Kasumi.Window
open Finset RawRank
variable {U V : List ℝ} {B : List Span} {l u : ℚ}

theorem labeled {α : Type} (W : List α) (f : α → Bool) :
    (W.filter f).length= #(univ.filter fun i : Fin W.length => f (W.get i)=true) := by
  have he : (List.finRange W.length).toFinset = univ := by ext i;simp
  have hn := (List.nodup_finRange W.length).filter (f ∘ W.get)
  have hc := List.toFinset_card_of_nodup hn
  rw [List.toFinset_filter,he] at hc
  have hu : (List.finRange W.length).map W.get=W := by
    rw [←List.ofFn_eq_map,List.ofFn_get]
  calc
    _ = (((List.finRange W.length).map W.get).filter f).length := by rw [hu]
    _ = _ := by rw [List.filter_map,List.length_map];exact hc.symm

def contained (B : List Span) (l u : ℚ) :=
  (B.filter fun r => decide (l≤r.1 ∧ r.2≤u)).length

theorem contained_eq (B : List Span) (l u : ℚ) :
    contained B l u= #(blockSet (fun i => (B.get i).1) (fun i => (B.get i).2) l u) := by
  simp [contained,labeled,blockSet]

noncomputable def fills (U : List ℝ) (l u : ℚ) :=
  (U.filter fun x => decide ((l:ℝ)≤x ∧ x≤(u:ℝ))).length

theorem fills_eq (U : List ℝ) (l u : ℚ) :
    fills U l u= #(pointSet U.get l u) := by
  simp [fills,labeled,pointSet]

theorem fills_perm (hp : U.Perm V) (l u : ℚ) : fills U l u=fills V l u :=
  (hp.filter _).length_eq

noncomputable def beyond (U : List ℝ) (l u : ℚ) :=
  positive (U.map fun p => side p l false) + positive (U.map fun p => side p u true)

theorem fills_complement (h : l≤u) (U : List ℝ) : fills U l u + beyond U l u=U.length := by
  have he : (l:ℝ)≤(u:ℝ) := by exact_mod_cast h
  induction U with
  | nil => rfl
  | cons x U ih =>
    simp only [beyond,fills,positive,List.map_cons,List.filter_cons,decide_eq_true_eq,side,
      Bool.false_eq_true,if_false,if_true,sub_pos,List.length_cons] at ih ⊢
    by_cases hl : x < (l:ℝ)
    · simp only [hl,not_le.mpr hl,not_lt.mpr (hl.le.trans he),false_and,
        if_pos,if_true,if_false,List.length_cons]
      omega
    by_cases hu : (u:ℝ) < x
    · simp only [hl,hu,not_le.mpr hu,and_false,if_true,if_false,List.length_cons]
      omega
    simp only [not_lt.mp hl,not_lt.mp hu,hl,hu,and_self,if_true,if_false,List.length_cons]
    omega

end Kasumi.Window
#print axioms Kasumi.Window.labeled
#print axioms Kasumi.Window.contained_eq
#print axioms Kasumi.Window.fills_eq
#print axioms Kasumi.Window.fills_perm
#print axioms Kasumi.Window.fills_complement
