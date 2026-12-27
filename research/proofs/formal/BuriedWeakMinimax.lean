import BuriedWeakPossible

/-! The exact conditional minimax radius for the train. One internal-current reading per tile and a deterministic componentwise error box define the information available to the estimator. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open Buried
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {p t x : ℝ} {w : Buried.Field}
open EulerRay (Axis Rates)
open StiffPhase (EOS)

variable (P : Setup) (a : Range) (ξ : ℝ) (B : Rect) (r : ℝ) {t₀ t₁ : ℝ} (i : I)
    {n : ℕ} (s ε : Fin n → ℝ)

def modelError (H W p : Fin n → ℝ) :=
  ∑ k, jointError P.L i (H k) (W k) (p k)

def exactRadius := ∑ k, jointRadius a P.L i (s k) (ε k)
def predictHeat := fun k => centralHeat a P.L i (s k) (ε k)
def predictWork := fun k => centralWork a P.L i (s k) (ε k)

theorem total_ceiling : exactRadius P a i s ε ≤
    ∑ k, min (ε k) (j i*(a.hi-a.lo)/4) :=
  Finset.sum_le_sum fun _ _ => radius_le ..


variable (hc : Continuous P.b) (hr : r^2=1) (ht : t₀ < t₁)
    (hj : Icc t₀ t₁ ⊆ times a) (hb : OpenRect B)
include hc hr ht hj hb

theorem uniform_bound {p : Fin n → ℝ} (hp : possible P a ξ B r i s ε t₀ t₁ p) :
    modelError P i (predictHeat P a i s ε) (predictWork P a i s ε) p ≤
      exactRadius P a i s ε := by
  have h := (possible_iff P a ξ B r i s ε hc hr ht hj hb p).mp hp
  exact Finset.sum_le_sum fun k _ => center_guarantee a P.L i _ _ (h k)

variable (h : ∀ k, compatible a P.L i (s k) (ε k))
include h

theorem uniform_adversary (H W : Fin n → ℝ) :
    ∃ p, possible P a ξ B r i s ε t₀ t₁ p ∧
      exactRadius P a i s ε + (∑ k, |H k+W k-midData a P.L i (s k) (ε k)|) ≤
        modelError P i H W p := by
  choose p hf he using fun k => attain_lower a P.L i (s k) (ε k) (h k) (H k) (W k)
  refine ⟨p,(possible_iff P a ξ B r i s ε hc hr ht hj hb p).mpr hf,?_⟩
  rw [exactRadius,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => he k

theorem exact_minimax :
    IsLeast {R : ℝ | ∃ H W : Fin n → ℝ, ∀ p, possible P a ξ B r i s ε t₀ t₁ p →
      modelError P i H W p ≤ R} (exactRadius P a i s ε) := by
  refine ⟨⟨_,_,fun _ hp => uniform_bound P a ξ B r i s ε hc hr ht hj hb hp⟩,?_⟩
  rintro R ⟨H,W,Hb⟩
  obtain ⟨p,hp,Hl⟩ := uniform_adversary P a ξ B r i s ε hc hr ht hj hb h H W
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans
    (Hl.trans (Hb p hp))

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.total_ceiling
#print axioms Kasumi.BuriedWeak.uniform_bound
#print axioms Kasumi.BuriedWeak.uniform_adversary
#print axioms Kasumi.BuriedWeak.exact_minimax
