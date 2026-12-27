import BuriedWeakAllocated

/-! Sharp deterministic minimax theorem for extensive shock heat, work and comparison gap under arbitrary adaptive local binary queries. Input profiles are realised by the coupled weak solutions. -/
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

variable {m : ℕ} (P : Setup) (a : Range) (ξ : ℝ) (B : Rect) (i : I)
    (d : Fin m → ℕ) (u E : ℝ)

def adaptiveRisk (m s : ℕ) := {R : ℝ | ∃ f : Profile m → Prediction, LocalBits s f ∧
    ∀ p : Profile m, (∀ k, Admits a (p k)) → ∀ T : Train a, T.points = List.ofFn p →
      loss P T ξ B u E (f p) ≤ R}

def localWord (k : Fin m) (v : ℝ) := acquire (fun x => decide (v ≤ x)) (d k) a.lo a.hi

theorem grouped_width (p q : Profile m) :
    combined u q - combined u p = 4*u*(∑ k, (q k-p k)) := by
  simp only [combined,trueHeat,trueWork,Finset.sum_sub_distrib]
  ring

variable {u} (hc : Continuous P.b) (hu : u ∈ times a)
include hc hu

theorem adaptive_achievable :
    allocationRadius a B d u ∈ adaptiveRisk P a ξ B u E m (∑ k, d k) := by
  refine ⟨_,read_parallel d (localWord a d) (distributed P a B 0 d u E),?_⟩
  intro p hp T hT
  apply distributed_bound P a ξ B 0 d E hu hc hT
  intro k
  exact (code_guarantee a P.L 0 (d k) (fun x => decide (p k ≤ x))
    (hp k) (fun _ _ => rfl)).2.2

theorem adaptive_minimax {n : ℕ} (hd : balanced d n) :
    IsLeast (adaptiveRisk P a ξ B u E m (∑ k, d k)) (allocationRadius a B d u) := by
  refine ⟨adaptive_achievable P a ξ B d E hc hu,?_⟩
  rintro R ⟨f,hf,hR⟩
  obtain ⟨p,q,hp,hq,he,hw⟩ := same_but_apart a d hf hd
  obtain ⟨T,hT⟩ := realise a hp
  obtain ⟨T',hT'⟩ := realise a hq
  have h₁ := hR p hp T hT
  have h₂ := hR q hq T' hT'
  rw [loss,ledger_error P a ξ B E hu hc hT,he] at h₁
  rw [loss,ledger_error P a ξ B E hu hc hT'] at h₂
  have h := (entry_lower B u E _ _ _ p q).trans (add_le_add h₁ h₂)
  rw [grouped_width] at h
  have he' := mul_le_mul_of_nonneg_left hw (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (area_nonnegative B)) hu.1)
  unfold allocationRadius
  linarith

theorem uniform_minimax (m n : ℕ) :
    IsLeast (adaptiveRisk P a ξ B u E m (m*n)) (batchRadius a B n m u) := by
  have hd : balanced (fun _ : Fin m => n) n := fun _ => Or.inl rfl
  have he := adaptive_minimax P a ξ B _ E hc hu hd
  have hr : allocationRadius a B (fun _ : Fin m => n) u = batchRadius a B n m u := by
    simp only [allocationRadius,sumWidth,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,batchRadius]
    ring
  simpa only [hr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using he

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.grouped_width
#print axioms Kasumi.BuriedWeak.adaptive_achievable
#print axioms Kasumi.BuriedWeak.adaptive_minimax
#print axioms Kasumi.BuriedWeak.uniform_minimax
