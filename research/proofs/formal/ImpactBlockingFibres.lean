import ImpactBlockingRobust

/-! A simultaneous test for two jets with the same noisy report.
Unknowns are the first jet and a difference in the uncertainty coordinates.
The two copies of each site always enter together. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Robust
open Quadratic Set
open scoped Pointwise

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {N : Set Quote} {B d : ℝ} {g : Quote → ℝ}

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {L : V →ₗ[ℝ] Quote} {E : Set V}

def sheet (t τ σ p q : ℝ) (A : ι → Reading) (i : ι) :=
  slice t τ σ p q 0 A (.inl i) ∩ ⋂ b, slice t τ σ p q 0 A (.inr b)

def shift (L : V →ₗ[ℝ] Quote) (d : ℝ) (x : State × V) : State :=
  (x.1.1+d,x.1.2+L x.2)

def cells (t τ σ p q : ℝ) (A : ι → Reading) (L : V →ₗ[ℝ] Quote) (E : Set V)
    (d : ℝ) : ι ⊕ Unit → Set (State × V) :=
  Sum.elim (fun i => {x | x.1 ∈ sheet t τ σ p q A i ∧
    shift L d x ∈ sheet t τ σ p q A i}) (fun _ => {x | x.2 ∈ E-E})

theorem sheet_states [Nonempty ι] {x : State} :
    x ∈ states t τ σ p q A ↔ ∀ i, x ∈ sheet t τ σ p q A i := by
  rcases x with ⟨u,r⟩
  rw [in_states]
  refine ⟨fun h i => ⟨h (.inl i),mem_iInter.mpr fun b => h (.inr b)⟩,?_⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  rintro h (j|b)
  · exact (h j).1
  exact mem_iInter.mp (h i).2 b

theorem pair_cells [Nonempty ι] {x : State × V} :
    (∀ i, x ∈ cells t τ σ p q A L E d (.inl i)) ↔
      x.1 ∈ states t τ σ p q A ∧ shift L d x ∈ states t τ σ p q A := by
  rw [sheet_states,sheet_states]
  exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,
    fun ⟨h1,h2⟩ i => ⟨h1 i,h2 i⟩⟩

theorem shared [Nonempty ι] :
    d ∈ chords (reportSet (states t τ σ p q A) (L '' E)) ↔
    ∃ x, ∀ i, x ∈ cells t τ σ p q A L E d i := by
  rw [chord_iff]
  constructor
  · rintro ⟨u,r,hu,hv⟩
    obtain ⟨s,h1,_,⟨z,hz,rfl⟩,rfl⟩ := in_report.mp hu
    obtain ⟨v,h2,_,⟨w,hw,rfl⟩,he⟩ := in_report.mp hv
    have hs : s+L (z-w) = v := by rw [map_sub,← add_sub_assoc,← he,add_sub_cancel_right]
    refine ⟨((u,s),z-w),?_⟩
    rintro (i|_)
    · refine pair_cells.mpr ⟨h1,?_⟩ i
      change (u+d,s+L (z-w)) ∈ states _ _ _ _ _ _
      rwa [hs]
    exact Set.sub_mem_sub hz hw
  rintro ⟨⟨⟨u,s⟩,y⟩,h⟩
  obtain ⟨h1,h2⟩ := pair_cells.mp (fun i => h (.inl i))
  obtain ⟨z,hz,w,hw,rfl⟩ := Set.mem_sub.mp (show y ∈ E-E from h (.inr ()))
  refine ⟨u,s+L z,in_report.mpr ⟨s,h1,L z,mem_image_of_mem _ hz,rfl⟩,
    in_report.mpr ⟨s+L (z-w),h2,L w,mem_image_of_mem _ hw,?_⟩⟩
  rw [map_sub,add_assoc,sub_add_cancel]

theorem sheet_convex (ht : 0 ≤ t) (i : ι) :
    Convex ℝ (sheet t τ σ p q A i) :=
  (convex_slice ht _ _ _ _ _ _ (.inl i)).inter
    (convex_iInter fun b => convex_slice ht _ _ _ _ _ _ (.inr b))

theorem shift_affine (L : V →ₗ[ℝ] Quote) (d : ℝ) (x y : State × V)
    {a b : ℝ} (hab : a+b = 1) :
    shift L d (a • x + b • y) = a • shift L d x + b • shift L d y := by
  apply Prod.ext
  · simp only [shift,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    linear_combination -d*hab
  simp only [shift,Prod.snd_add,Prod.fst_add,Prod.smul_fst,Prod.smul_snd,map_add,map_smul,
    smul_add]
  abel

theorem cells_convex (ht : 0 ≤ t) (hc : Convex ℝ E) (i : ι ⊕ Unit) :
    Convex ℝ (cells t τ σ p q A L E d i) := by
  rcases i with i|z
  · intro x hx y hy a b ha hb hab
    have hh := sheet_convex (A := A) (τ := τ) (σ := σ) (p := p) (q := q) ht i
    refine ⟨hh hx.1 hy.1 ha hb hab,?_⟩
    rw [shift_affine L d x y hab]
    exact hh hx.2 hy.2 ha hb hab
  exact (hc.sub hc).linear_preimage (LinearMap.snd ℝ State V)

end Kasumi.Impact.Envelope.Blocking.Robust
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.sheet_states
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.pair_cells
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.shared
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.sheet_convex
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.shift_affine
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.cells_convex
