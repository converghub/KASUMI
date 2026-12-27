import BoxCurvature

/-! Putting as much pressure as possible in the largest intervals maximizes every convex response simultaneously. No subset enumeration or continuous optimization is needed. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

theorem pack_sorted_bound (hf : ConvexResponse F G) (hp : Sound P) (h : FitsRow P X)
    (hx : X.Pairwise (·≤·)) (ht : t≤top P) (h₀ : X.sum≤t)
    (hw : ∀ x∈X, w≤G x) : w*(t-X.sum)≤total F (pack P t)-total F X := by
  unfold FitsRow at h
  induction h generalizing t w with
  | nil =>
    have hh : t=0 := ht.antisymm h₀
    rw [hh];simp [pack,drain]
  | @cons I x P X hI h ih =>
    have hh : FitsRow (I::P) (x::X) := matched.mpr ⟨hI,h⟩
    have hr := regular hh
    have tv := (sum_allowed hh).1.trans h₀
    have hs := residual hr (t:=t) ⟨tv,ht⟩
    have hx' := (sound_cons.mp hp).1
    have hxx := hx'.trans_le hI.1
    have hy := hx'.trans_le hs.1.1
    obtain ⟨hyx,hys⟩ := List.pairwise_cons.mp hx
    have htail : X.sum≤keep I P t := le_min
      (by rw [List.sum_cons] at h₀;linarith only [h₀,hI.1]) (sum_allowed h).2
    have hg := ih (sound_cons.mp hp).2 hys hs.2.2 htail
      (fun y h' => hf.increasing x hxx y (hyx y h'))
    have ha := hf.support x hxx _ hy
    have hl := mul_le_mul_of_nonneg_right (hw x List.mem_cons_self) (sub_nonneg.mpr h₀)
    apply hl.trans
    rw [List.sum_cons,pack_cons,total_cons,total_cons]
    have hc := congrArg (G x*·) (consumes I P t)
    dsimp only at hc
    linarith only [ha,hg,hc]

theorem pack_maximum (hf : ConvexResponse F G) (hp : Sound P) (ho : Ordered P)
    (h : FitsRow P X) : total F X≤total F (pack P X.sum) := by
  obtain ⟨Y,he,hh,hs⟩ := sorted h ho
  cases Y with
  | nil =>
    have hX : X=[] := by simpa using he.symm
    subst X
    have hp' : P=[] := List.eq_nil_of_length_eq_zero (count h)
    subst P
    exact le_rfl
  | cons z Y =>
    have hz := domain_above hp hh z List.mem_cons_self
    have hc : ∀ y∈z::Y, G z≤G y := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · rfl
      exact hf.increasing z hz y ((List.pairwise_cons.mp hs).1 _ hy)
    have hg := pack_sorted_bound hf hp hh hs (sum_allowed hh).2 le_rfl hc
    rw [sub_self,mul_zero,sub_nonneg,he.sum_eq] at hg
    exact ((he.map F).sum_eq.symm).trans_le hg

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.pack_sorted_bound
#print axioms Kasumi.PressureBox.pack_maximum
