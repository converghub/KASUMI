import ImpactFieldIntegral

/-! Test functions can be nonzero on the common lip. Vanishing is
imposed only on the exterior coordinate faces of the two strips. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge MeasureTheory

variable {S : Stack} (w : Window S)

def OuterZero (φ : Bool → Scalar) := ∀ (b : Bool) (z : X),
  z 0 = w.start ∨ z 0 = w.finish ∨ z 1 = w.left ∨ z 1 = w.right ∨
  z 2 = (if b then 1 else 0) ∨ z 3 = 0 ∨ z 3 = 1 → φ b z = 0

variable {φ : Bool → Scalar}

theorem exterior_zero (j : Channel) (hs : OuterZero w φ) (b : Bool) (R : Row)
    (a e : ℝ) (hl : R.west = still w.left) (hr : R.east = still w.right) :
    exterior a e j (φ b) b R = 0 := by
  have hx : ∀ z : X, z 1 = w.left → φ b z = 0 :=
    fun z h => hs b z (.inr (.inr (.inl h)))
  have hy : ∀ z : X, z 1 = w.right → φ b z = 0 :=
    fun z h => hs b z (.inr (.inr (.inr (.inl h))))
  rw [exterior,Row.left,Row.right,hl,hr,end_face _ _ _ _ hx,end_face _ _ _ _ hy,
    sub_zero,zero_add]
  clear hl hr
  induction R with
  | cell l r B =>
    have h (y : Vec) : φ b (chart l r ((2 : Slot).insertNth (if b then 1 else 0) y)) = 0 :=
      hs b _ (.inr (.inr (.inr (.inr (.inl rfl)))))
    have k (y : Vec) : φ b (chart l r ((3 : Slot).insertNth 0 y)) = 0 :=
      hs b _ (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
    have t (y : Vec) : φ b (chart l r ((3 : Slot).insertNth 1 y)) = 0 :=
      hs b _ (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
    simp only [Row.volume,side,test,h,k,t,zero_mul,mul_zero,integral_zero,sub_zero,add_zero]
  | join L R c q ihl ihr =>
    rw [Row.volume,ihl,ihr,add_zero]

theorem four_zero {f : Bool → Bool → ℝ} (h : ∀ b i, f b i = 0) : four f = 0 := by
  simp only [four,both,h,add_zero]

theorem field_boundary (d : Setup) (j : Channel) (hs : OuterZero w φ) :
    sectionAt d j φ (waiting w) w.start = 0 ∧
    sectionAt d j φ (coupled w) w.finish = 0 ∧
    boundary d w j φ = 0 := by
  refine ⟨four_zero (fun b _ => Row.end_zero _ _ (fun z h => hs b z (.inl h))),
    four_zero (fun b _ => Row.end_zero _ _ (fun z h => hs b z (.inr (.inl h)))),?_⟩
  have hz (a e : ℝ) (T : Ribbon)
      (h : ∀ b i, (sheet d b i T).west = still w.left ∧
        (sheet d b i T).east = still w.right) : outside d a e j φ T = 0 :=
    four_zero fun b i => exterior_zero w j hs b _ a e (h b i).1 (h b i).2
  rw [boundary,timeline,hz _ _ (waiting w) (fun _ _ => ⟨rfl,rfl⟩),
    hz _ _ (crossing w) (fun _ _ => ⟨w.gas_ends.1,rfl⟩),
    hz _ _ (coupled w) (fun _ _ => ⟨w.gas_ends.1,rfl⟩),add_zero,add_zero]

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.exterior_zero
#print axioms Kasumi.Impact.Film.four_zero
#print axioms Kasumi.Impact.Film.field_boundary
