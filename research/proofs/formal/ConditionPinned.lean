import ConditionDevices

/-! An allowed product is realized by an actual pressure train. Its direction in the pencil governs the sign of every oriented probe. -/
namespace Kasumi.Condition
open Fiber Buried Buried.Hermite PressureScan
open Buried.Moment Buried.Moment.Higher

variable {a : Range} {N k m i j : ℕ} {x y z c : ℝ} {v : ℕ → ℚ} {A B : Train a}
variable {o : Data} {P : List Device} {f : Device}

theorem pin_value (ha : Pinned o A x) : Buried.product A=x := by
  rw [Buried.product,ha.1,ha.2,final]

theorem hold_at (h : Basis o a) (x : ℝ) :
    Fits (matrices o) x ↔ ∃ A : Train a, Pinned o A x := by
  have hn : 0<o.n := by have := h.length;omega
  rw [Fiber.Fits,exact_system o h.model,system_iff]
  have hp : computed a o.n o.s (realRow o.raw) 0=1 := origin _ _
  rw [feasible_iff hn (monic _ _ hp hn),←row_exact o h.model]
  rfl

theorem same_prefix (h : Basis o a) (ha : Pinned o A x) :
    ∀ j < o.n, computed a o.n o.s (realRow o.raw) j=coeffs A.points j := by
  intro j hj
  rw [ha.2,fixed _ _ _ hj,row_exact o h.model]

theorem pairing (h : Basis o a) (ha : Pinned o A x) (hb : Pinned o B y) :
    Pair o.n A B := by
  have hi : Buried.decode a o.s (realRow o.raw) 0=A.points.length := by
    rw [Buried.decode,h.count,ha.1];ring
  have hj : Buried.decode a o.s (realRow o.raw) 0=B.points.length := by
    rwa [hb.1,←ha.1]
  have h₁ := invert_row hi (same_prefix h ha)
  have h₂ := invert_row hj (same_prefix h hb)
  refine ⟨ha.1,hb.1,fun k hk => ?_⟩
  have hn := h.length
  exact (h₁ k (by omega)).symm.trans (h₂ k (by omega))

theorem ordered_inverse (h : Basis o a) (ha : Pinned o A x)
    (hb : Pinned o B y) (hxy : x≤y) : Extremal.inverse B≤Extremal.inverse A := by
  have hp := pairing h ha hb
  have hn := h.length
  rw [←(signed_equiv hn hp).2,←product_gap (by omega) ha.1 hb.1 hp.matches',
    pin_value ha,pin_value hb]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hxy)

theorem one_at_collapse (h : a.lo=a.hi) (g : ℝ → ℝ) (T : Train a) :
    testSum T.points g=T.points.length*g a.lo := by
  have he : testSum T.points g=testSum T.points (fun _ => g a.lo) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    obtain ⟨hl,hh⟩ := T.valid p hp
    exact congrArg g (le_antisymm (hh.trans_eq h.symm) hl)
  rw [he,test_constant]

theorem oriented (h : Basis o a) (hp : Okay a P) : RightWay (matrices o) (tests o P) := by
  intro b hb x hx y hy hxy
  rw [as_list] at hb
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
  obtain ⟨A,ha⟩ := (hold_at h x).mp hx
  obtain ⟨B,hb⟩ := (hold_at h y).mp hy
  rw [observe ha hf,observe hb hf]
  rcases a.valid.eq_or_lt with he|he
  · rw [one_at_collapse he _ A,one_at_collapse he _ B,ha.1,hb.1]
  exact sub_nonneg.mp (sign_diff (sensor o.n f.degree (hp f hf).1).toResponse
    he h.length (pairing h ha hb) (ordered_inverse h ha hb hxy))

end Kasumi.Condition
#print axioms Kasumi.Condition.pin_value
#print axioms Kasumi.Condition.hold_at
#print axioms Kasumi.Condition.same_prefix
#print axioms Kasumi.Condition.pairing
#print axioms Kasumi.Condition.ordered_inverse
#print axioms Kasumi.Condition.one_at_collapse
#print axioms Kasumi.Condition.oriented
