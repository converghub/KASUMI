import BuriedWeakOptimal

/-! Every vector in the product of the scalar intervals is attained by a tiled weak solution with the given range, geometry and constitutive parameters. -/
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

def possible (t₀ t₁ : ℝ) (p : Fin n → ℝ) :=
  ∃ T : Train a, T.points = List.ofFn p ∧
    ∀ k : Fin n, |s k-signal P T ξ B r t₀ t₁ i .internal k.val| ≤ ε k

theorem realise {p : Fin n → ℝ} (h : ∀ k, Admits a (p k)) :
    ∃ T : Train a, T.points = List.ofFn p := by
  refine ⟨⟨List.ofFn p,?_⟩,rfl⟩
  intro q hq
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hq
  exact h k

theorem list_position {T : Train a} {p : Fin n → ℝ}
    (h : T.points = List.ofFn p) (k : Fin n) :
    ∃ j : Index T, j.val=k.val ∧ T.points.get j=p k := by
  have he : T.points.length = n := by rw [h,List.length_ofFn]
  refine ⟨k.cast he.symm,rfl,?_⟩
  rw [List.get_eq_getElem]
  change T.points[k.val]'(by rw [he]; exact k.isLt) = p k
  simp only [h,List.getElem_ofFn]

variable (hc : Continuous P.b) (hr : r^2=1) (ht : t₀ < t₁)
    (hj : Icc t₀ t₁ ⊆ times a) (hb : OpenRect B)
include hc hr ht hj hb

theorem possible_iff (p : Fin n → ℝ) :
    possible P a ξ B r i s ε t₀ t₁ p ↔ ∀ k, feasible a P.L i (s k) (ε k) (p k) := by
  constructor
  · rintro ⟨T,hT,h⟩ k
    obtain ⟨j,hj',hp⟩ := list_position a hT k
    have he := h k
    rw [←hj',internal_signal P T ξ j B r hc hr ht hj hb,hp] at he
    exact ⟨hp ▸ ok T j,he⟩
  intro h
  obtain ⟨T,hT⟩ := realise a (p:=p) fun k => (h k).1
  refine ⟨T,hT,?_⟩
  intro k
  obtain ⟨j,hj',hp⟩ := list_position a hT k
  rw [←hj',internal_signal P T ξ j B r hc hr ht hj hb,hp]
  exact (h k).2

theorem consistency :
    (∃ p, possible P a ξ B r i s ε t₀ t₁ p) ↔
    ∀ k, compatible a P.L i (s k) (ε k) := by
  constructor
  · rintro ⟨p,hp⟩ k
    exact (feasibility a P.L i _ _).mpr
      ⟨_,(possible_iff P a ξ B r i s ε hc hr ht hj hb p).mp hp k⟩
  intro h
  choose p hp using fun k => (feasibility a P.L i _ _).mp (h k)
  exact ⟨p,(possible_iff P a ξ B r i s ε hc hr ht hj hb p).mpr hp⟩

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.realise
#print axioms Kasumi.BuriedWeak.list_position
#print axioms Kasumi.BuriedWeak.possible_iff
#print axioms Kasumi.BuriedWeak.consistency
