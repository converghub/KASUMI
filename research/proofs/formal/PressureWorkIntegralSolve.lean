import PressureWorkRational

/-! For rational graph data every pressure iterate is obtainable by integer updates and one final decode. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable {p : Vec V} {u : Vec E} (hw : RationalVec g.w) (hs : RationalVec g.s)
  (hu : RationalVec u) (hp : RationalVec p)

omit [Fintype E] in
theorem decoded_rational (M L : ℕ) (e : Encoded V) (he : IntegerCode e)
    (p : Vec V) (hp : RationalVec p) : RationalVec (decode p e M L).x := by
  obtain ⟨q,hq⟩ := hp
  obtain ⟨hx,_,_,hd⟩ := he
  obtain ⟨d,hd⟩ := hd
  have hn : ∀ i, ∃ n : ℤ, e.x i=n := hx
  choose n hv using hn
  refine ⟨fun i => q i+(M:ℚ)/((L:ℚ)*d)*n i,?_⟩
  intro i
  simp [decode,hq,hd,hv]

include hw hs hu hp
theorem rational_finite :
    ∃ M L : ℕ, 0 < M ∧ 0 < L ∧ Cleared g M ∧ IntegralVec ((L:ℝ) • residual g u p) ∧
      ∀ n : ℕ,
      let e := integerRun g u p (fun _ _ => 1) (fun _ _ => 1) M L n
      IntegerCode e ∧ 0 < e.den ∧ RationalVec (decode p e M L).x ∧
      (Solves g u (decode p e M L).x ↔ steps g u p ≤ n) := by
  obtain ⟨M,hM,hc⟩ := common_weights g hw hs
  obtain ⟨L,hL,hr⟩ := common_denominator (rational_residual g hw hs hu hp)
  refine ⟨M,L,hM,hL,hc,hr,fun n => ?_⟩
  obtain ⟨hi,hd,_,he⟩ := unnormalized g u p (by exact_mod_cast hM)
    (by exact_mod_cast hL) hc hr n
  exact ⟨hi,hd,decoded_rational M L _ hi p hp,he⟩

theorem rational_pressure : ∃ q, RationalVec q ∧ Solves g u q := by
  obtain ⟨_,_,_,_,_,_,hh⟩ := rational_finite g hw hs hu hp
  obtain ⟨_,_,hr,hq⟩ := hh (steps g u p)
  exact ⟨_,hr,hq.mpr le_rfl⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.decoded_rational
#print axioms Kasumi.PressureWork.rational_finite
#print axioms Kasumi.PressureWork.rational_pressure
