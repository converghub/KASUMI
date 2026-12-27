import HybridSharpExtrema

/-! The actual largest clock, including the exact rational implementation. At positive time, equality holds exactly when the sum is a member of the list. -/
noncomputable section
namespace Kasumi.HybridSharp
open BuriedFV PressureBox InstrumentReview

def mesh (X : List ℝ) : ℝ := X.foldr max 0

def share (n : ℕ) (X : List ℝ) := cappedGap n (mesh X) X / whole n X

variable {X : List ℝ} {x : ℝ} {n : ℕ}

theorem mesh_controls (hx : x∈X) : x≤mesh X := by
  induction X with
  | nil => simp at hx
  | cons y X ih =>
    change x≤max y (mesh X)
    rcases List.mem_cons.mp hx with he|he
    · exact he.trans_le (le_max_left _ _)
    exact (ih he).trans (le_max_right _ _)

theorem mesh_or_zero (X : List ℝ) : mesh X=0 ∨ mesh X∈X := by
  induction X with
  | nil => exact Or.inl rfl
  | cons x X ih =>
    change max x (mesh X)=0 ∨ max x (mesh X)∈x::X
    rcases le_total x (mesh X) with h|h
    · rw [max_eq_right h]
      exact ih.imp_right (fun hh => List.mem_cons_of_mem _ hh)
    rw [max_eq_left h]
    exact Or.inr List.mem_cons_self

theorem mesh_in (ht : 0<X.sum) : mesh X∈X := by
  rcases mesh_or_zero X with h|h
  · exact False.elim (not_le.mpr ht
      (sum_nonpos X (fun x hx => (mesh_controls hx).trans_eq h)))
  exact h

theorem mesh_pos (ht : 0<X.sum) : 0<mesh X := by
  by_contra! h
  exact not_le.mpr ht (sum_nonpos X (fun x hx => (mesh_controls hx).trans h))

theorem mesh_total (w : Small X) : mesh X≤X.sum := by
  rcases mesh_or_zero X with h|h
  · rw [h]
    exact List.sum_nonneg w.nonneg
  exact List.single_le_sum w.nonneg _ h

theorem mesh_sum (w : Small X) (ht : 0<X.sum) :
    X.sum=mesh X ↔ X.sum∈X := by
  constructor
  · intro h
    rw [h]
    exact mesh_in ht
  exact fun h => le_antisymm (mesh_controls h) (mesh_total w)

theorem share_bound (w : Small X) (ht : 0<X.sum) (hn : 1≤n) :
    share n X ≤ X.sum*|stepDiff n| ∧
      (share n X = X.sum*|stepDiff n| ↔ X.sum∈X) := by
  obtain ⟨hl,he⟩ := sharp_ratio w ht hn (mesh_in ht)
  exact ⟨hl,he.trans ((only_positive w (mesh_in ht)).symm.trans (mesh_sum w ht))⟩

theorem mesh_lift (X : List ℚ) :
    ((X.foldr max 0 : ℚ):ℝ)=mesh (X.map (fun x : ℚ => (x:ℝ))) := by
  induction X with
  | nil => simp [mesh]
  | cons x X ih =>
    simp only [mesh,List.map_cons,List.foldr_cons,Rat.cast_max]
    exact congrArg (max (x:ℝ)) ih

theorem mesh_cast (q : QInput) (hv : validInput q=true) :
    (meshSize q:ℝ)=mesh (increments (asRange q hv) (qSteps q)) := by
  rw [meshSize,mesh_lift]
  simp [qClock_cast q hv,increments,qSteps,List.map_map,Function.comp_def]

end Kasumi.HybridSharp
#print axioms Kasumi.HybridSharp.mesh_controls
#print axioms Kasumi.HybridSharp.mesh_or_zero
#print axioms Kasumi.HybridSharp.mesh_in
#print axioms Kasumi.HybridSharp.mesh_pos
#print axioms Kasumi.HybridSharp.mesh_total
#print axioms Kasumi.HybridSharp.mesh_sum
#print axioms Kasumi.HybridSharp.share_bound
#print axioms Kasumi.HybridSharp.mesh_lift
#print axioms Kasumi.HybridSharp.mesh_cast
