import BuriedWeakChart

/-! The strip formula uses FTC and Fubini in the reference rectangle. Both spatial integrals on the time faces and the volume integral are back in physical coordinates. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
variable {J : Set ℝ} {t₀ t₁ : ℝ}
variable (l r : Wall) (A B : Jet J)

def relative (A B : Jet J) (w : Wall) (t : ℝ) :=
  B.val t (w.pos t)-w.speed*A.val t (w.pos t)

def twoD (l r : Wall) (t₀ t₁ : ℝ) (S : Scalar) :=
  ∫ t in t₀..t₁, ∫ x in l.pos t..r.pos t, S t x

theorem transported_left (t : ℝ) : (transported l r A B).val t 0 = relative A B l t := by
  simp only [transported,val_sub,pull_val,val_mul,val_moving,val_chart,mul_zero,add_zero,relative]

theorem transported_right (t : ℝ) : (transported l r A B).val t 1 = relative A B r t := by
  simp [transported,val_sub,pull_val,val_mul,val_moving,val_chart,relative]

theorem divergence_change (t : ℝ) (ht : t ∈ J) :
    (∫ z in (0:ℝ)..1, ((swept l r A).dt t z+(transported l r A B).dx t z)) =
      ∫ x in l.pos t..r.pos t, A.dt t x+B.dx t x := by
  have hf : Continuous (fun x => A.dt t x+B.dx t x) :=
    (horizontal A.ct ht).add (horizontal B.cx ht)
  rw [←chart_change (J:=J) l r t _ hf]
  apply intervalIntegral.integral_congr
  intro z _
  exact cancellation l r t z A B

theorem gauss (ht : t₀ ≤ t₁) (hj : Icc t₀ t₁ ⊆ J) :
    (∫ x in l.pos t₁..r.pos t₁, A.val t₁ x) -
    (∫ x in l.pos t₀..r.pos t₀, A.val t₀ x) +
    ((∫ t in t₀..t₁, relative A B r t)-(∫ t in t₀..t₁, relative A B l t)) =
    twoD l r t₀ t₁ (fun t x => A.dt t x+B.dx t x) := by
  have h := Rectangle.gauss ht zero_le_one (swept l r A).val (transported l r A B).val
    (swept l r A).dt (transported l r A B).dx
    (fun t h x _ => along_t _ (hj h) x)
    (fun t h x _ => along_x _ (hj h) x)
    (box (swept l r A).ct hj) (box (transported l r A B).cx hj)
    (box (swept l r A).cv hj) (box (transported l r A B).cv hj)
  have hf := box (l:=0) (r:=1) (transported l r A B).cv hj
  rw [intervalIntegral.integral_sub
    (Rectangle.timeSlice ht hf (right_mem_Icc.mpr zero_le_one))
    (Rectangle.timeSlice ht hf (left_mem_Icc.mpr zero_le_one)),
    swept_change _ _ _ _ (hj (right_mem_Icc.mpr ht)),
    swept_change _ _ _ _ (hj (left_mem_Icc.mpr ht))] at h
  simp only [transported_right,transported_left] at h
  refine h.trans ?_
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t h
  exact divergence_change l r A B t (hj h)

theorem twoD_congr {S Z : Scalar} (ht : t₀ ≤ t₁)
    (h : ∀ t ∈ Icc t₀ t₁, ∀ x, S t x=Z t x) : twoD l r t₀ t₁ S=twoD l r t₀ t₁ Z := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro t ht'
  exact intervalIntegral.integral_congr (fun x _ => h t ht' x)

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.transported_left
#print axioms Kasumi.BuriedWeak.transported_right
#print axioms Kasumi.BuriedWeak.divergence_change
#print axioms Kasumi.BuriedWeak.gauss
#print axioms Kasumi.BuriedWeak.twoD_congr
