import SparseSupport

/-! Any closed windows in the signed powers are allowed, including disconnected windows and exact equalities. -/
noncomputable section
namespace Kasumi.Buried.Moment.Sparse
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {R W : Train a} {d e : ℝ} {P Q : ℝ[X]}

variable {F G H J : ℝ → ℝ} {U : Finset ℝ} {R₀ R₁ : Finset ℕ} {c b₀ : ℕ → ℝ}

variable {o : ℝ} {I : Finset ℕ} {v : ℝ}

variable {r : Coords N}

variable {C : ℕ → Set ℝ}

def domain (o : ℝ) (a : Range) (N : ℕ) (I : Finset ℕ) (C : ℕ → Set ℝ) :=
  feasible a (signs (N:=N)) 0 ∩ {x | ∀ i : ↥I, freq o i.val x ∈ C i.val}

def fits (o : ℝ) (N : ℕ) (I : Finset ℕ) (C : ℕ → Set ℝ) (S T : Train a) :=
  S.points.length=N ∧ T.points.length=N ∧ ∀ i∈I, contrast o (i+1) S T ∈ C i

def active (o : ℝ) (I : Finset ℕ) (C : ℕ → Set ℝ) (S T : Train a) := by
  classical
  exact I.filter (fun i => contrast o (i+1) S T ∉ interior (C i))

theorem eval_freq (hs : row r true=S.points) (ht : row r false=T.points) (i : ℕ) :
    freq o i r=contrast o (i+1) S T := by
  rw [freq,signed_sum,hs,ht];rfl

theorem feasible_iff_rows (hs : row r true=S.points) (ht : row r false=T.points) :
    r∈domain o a N I C ↔ fits o N I C S T := by
  have hx : S.points.length=N := by rw [←hs,count_row]
  have hy : T.points.length=N := by rw [←ht,count_row]
  have hz : r∈feasible a signs 0 := (feasible_iff _ _ _ hs ht).mpr
    (fun i hi => by rw [Nat.eq_zero_of_le_zero hi];exact Pencil.zero_match hx hy)
  constructor
  · intro hr
    exact ⟨hx,hy,fun i hi => (eval_freq (o:=o) hs ht i) ▸ (hr.2 ⟨i,hi⟩)⟩
  intro hf
  exact ⟨hz,fun i => (eval_freq (o:=o) hs ht i.val).symm ▸ (hf.2.2 i i.property)⟩

theorem continuous_freq (N i : ℕ) : Continuous (freq (N:=N) o i) :=
  Balanced.w_cont _ ((continuous_id.sub continuous_const).pow _)

theorem compact_domain' (a : Range) (N : ℕ) (hc : ∀ i∈I, IsClosed (C i)) :
    IsCompact (domain o a N I C) := by
  let B (i : ↥I) := {r : Coords N | freq o i.val r∈C i.val}
  have h : domain o a N I C=feasible a signs 0 ∩ ⋂ i, B i := by
    ext x;simp only [domain,Set.mem_inter_iff,B,Set.mem_iInter,Set.mem_setOf_eq]
  rw [h]
  exact (compact_domain ..).inter_right (isClosed_iInter (fun i =>
    (hc i i.property).preimage (continuous_freq (o:=o) N i)))

end Kasumi.Buried.Moment.Sparse
#print axioms Kasumi.Buried.Moment.Sparse.eval_freq
#print axioms Kasumi.Buried.Moment.Sparse.feasible_iff_rows
#print axioms Kasumi.Buried.Moment.Sparse.continuous_freq
#print axioms Kasumi.Buried.Moment.Sparse.compact_domain'
