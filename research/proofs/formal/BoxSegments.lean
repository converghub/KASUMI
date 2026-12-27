import BoxProjected

/-! Every intermediate shock value at fixed total pressure is attained by a continuous path inside the pressure box. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}


def blend (t : K) (x y : K) := (1-t)*x+t*y
def path (X Y : List K) (t : K) := List.zipWith (blend t) X Y

theorem between (h : t∈Icc (0:ℝ) 1) (hx : x∈Icc a b) (hy : y∈Icc a b) :
    blend t x y∈Icc a b := by
  have ht := sub_nonneg.mpr h.2
  have h₀ := h.1
  unfold blend
  exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left hx.1 ht,mul_le_mul_of_nonneg_left hy.1 h₀],
    by nlinarith only [mul_le_mul_of_nonneg_left hx.2 ht,mul_le_mul_of_nonneg_left hy.2 h₀]⟩

theorem link (hx : FitsRow P X) (hy : FitsRow P Y) :
    path X Y 0=X ∧ path X Y 1=Y ∧ (path X Y t).sum=blend t X.sum Y.sum ∧
    (t∈Icc (0:ℝ) 1 → FitsRow P (path X Y t)) := by
  unfold FitsRow at hx
  induction hx generalizing Y with
  | nil =>
    have hY := (count hy).symm
    have hu : Y=[] := List.eq_nil_of_length_eq_zero hY
    rw [hu]
    exact ⟨rfl,rfl,by simp [path,blend],fun _ => List.Forall₂.nil⟩
  | @cons I x P X hx _ ih =>
    cases Y with
    | nil => simp [FitsRow] at hy
    | cons y Y =>
      obtain ⟨hy,hY⟩ := matched.mp hy
      obtain ⟨ha,hb,hc,hd⟩ := ih hY
      refine ⟨?_,?_,?_,fun ht => matched.mpr ⟨between ht hx hy,hd ht⟩⟩
      · change blend 0 x y::path X Y 0=_
        rw [ha];simp [blend]
      · change blend 1 x y::path X Y 1=_
        rw [hb];simp [blend]
      change (blend t x y::path X Y t).sum=_
      rw [List.sum_cons,hc,List.sum_cons,List.sum_cons]
      unfold blend;ring

theorem smooth_path (h : ContinuousOn F (Ioi 1)) (hp : Sound P)
    (hx : FitsRow P X) (hy : FitsRow P Y) :
    ContinuousOn (fun t => total F (path X Y t)) (Icc (0:ℝ) 1) := by
  unfold FitsRow at hx
  induction hx generalizing Y with
  | nil => exact continuousOn_const
  | @cons I x P X hx _ ih =>
    cases Y with
    | nil => simp [FitsRow] at hy
    | cons y Y =>
      obtain ⟨hy,hY⟩ := matched.mp hy
      obtain ⟨hi,hs⟩ := sound_cons.mp hp
      have hv : Continuous (fun t : ℝ => blend t x y) := by unfold blend;fun_prop
      have he := h.comp hv.continuousOn
        (show MapsTo (fun t : ℝ => blend t x y) (Icc 0 1) (Ioi 1) from
          fun _ ht => hi.trans_le (between ht hx hy).1)
      exact he.add (ih hs hY)

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.between
#print axioms Kasumi.PressureBox.link
#print axioms Kasumi.PressureBox.smooth_path
