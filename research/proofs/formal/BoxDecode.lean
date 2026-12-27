import BoxPhysical

/-! Recover just three unknown coordinates from any proposed report. The transformation is bijective on reports faithful to the known terms and the balance. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

open BuriedFV BuriedFV.Method
variable {A : Buried.Range} {τ : List ℝ} {R : ℝ} {u₀ : Components}
variable (D₀ α₀ : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (B₀ : ℝ → ℝ) (y₀ : ℝ)
variable (H : Range P a b) (hI : inside A.lo A.hi P) (hτ : Schedule A τ)


def recoverLoad (A : Buried.Range) (n : ℕ) (τ : List ℝ) (u : Components) :=
  (n*changeExact A τ.sum-u.space)/(4*τ.sum)-3*n
def recoverHeat (τ : List ℝ) (u : Components) := u.shock/(4*τ.sum)
def recoverWork (n : ℕ) (τ : List ℝ) (u : Components) := u.compression/(4*τ.sum)+n

theorem decode_balance (ht : 0<τ.sum) (hh : balancedSheet A n τ u₀) :
    recoverWork n τ u₀=recoverLoad A n τ u₀-recoverHeat τ u₀ := by
  rcases hh with ⟨hw,hy,hi,hc⟩
  rw [closeSum,hw,hy,hi,timeError,iterError] at hc
  unfold recoverLoad recoverHeat recoverWork
  field_simp
  linarith only [hc]

def protects (P : List (Span ℝ)) (a b : ℝ) (A : Buried.Range)
    (τ : List ℝ) (u : Components) (R : ℝ) :=
  ∀ X∈Domain P a b, Within R (physical A P.length τ X) u

theorem protects_iff (hI : inside A.lo A.hi P) (hτ : Schedule A τ) :
    protects P a b A τ u₀ R ↔ ∀ (X) (hx : X∈Domain P a b),
    Within R (exactTerms D₀ α₀ L hL B₀ y₀ (trainOf hI hx) τ) u₀ := by
  simp only [protects,model _ _ _ _ _ _ hI _ hτ]

theorem undo (ht : 0<t) (he : t*(x-y)=z) (hh : |z|≤R) : |x-y|≤R/t := by
  rw [le_div_iff₀ ht,mul_comm,←abs_of_pos ht,←abs_mul,he]
  exact hh

theorem unpack (ht : 0<τ.sum) (hh : protects P a b A τ u₀ R) :
    Common (Domain P a b) List.sum (total heat) 1 (recoverLoad A P.length τ u₀)
      (recoverHeat τ u₀) (recoverWork P.length τ u₀) (R/(4*τ.sum)) := by
  have hp : 0<4*τ.sum := by positivity
  refine ⟨fun X hx => undo hp ?_ ((abs_sub_comm _ _).trans_le (hh X hx).space),
          fun X hx => undo hp ?_ (hh X hx).shock,
          fun X hx => undo hp ?_ (hh X hx).work⟩
  · simp only [physical,sheet,recoverLoad];rw [mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne'];ring
  · simp only [physical,sheet,recoverHeat];rw [mul_sub,mul_div_cancel₀ _ hp.ne']
  · simp only [physical,sheet,recoverWork];rw [mul_sub,mul_add,mul_div_cancel₀ _ hp.ne'];ring

theorem redo (ht : 0≤t) (he : z=t*(x-y)) (hh : |x-y|≤r) : |z|≤t*r := by
  rw [he,abs_mul,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left hh ht

theorem repack (A : Buried.Range) (ht : 0≤τ.sum)
    (hh : Common (Domain P a b) List.sum (total heat) 1 x y z r)
    (hR : 4*τ.sum*r≤R) :
    protects P a b A τ (sheet A P.length τ x y z) R := by
  intro X hx
  have hp : 0≤4*τ.sum := by positivity
  have hr := (abs_nonneg _).trans (hh.1 X hx)
  have h₀ := (mul_nonneg hp hr).trans hR
  refine ⟨(redo hp ?_ (hh.2.2 X hx)).trans hR,(redo hp ?_ (hh.2.1 X hx)).trans hR,
    ?_,?_,?_,?_⟩
  · simp only [physical,sheet];ring
  · simp only [physical,sheet];ring
  · simpa only [physical,sheet,sub_self,abs_zero] using h₀
  · rw [abs_sub_comm]
    apply le_trans _ hR
    exact redo hp (by simp only [physical,sheet];ring) (hh.1 X hx)
  · simpa only [physical,sheet,sub_self,abs_zero] using h₀
  · simpa only [physical,sheet,sub_self,abs_zero] using h₀

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.decode_balance
#print axioms Kasumi.PressureBox.protects_iff
#print axioms Kasumi.PressureBox.undo
#print axioms Kasumi.PressureBox.unpack
#print axioms Kasumi.PressureBox.redo
#print axioms Kasumi.PressureBox.repack
