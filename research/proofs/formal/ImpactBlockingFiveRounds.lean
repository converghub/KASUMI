import ImpactBlockingFrontier

/-! Five accepted subsets suffice, regardless of how ties are broken or
which acceptable subsets are chosen. Global and local optima share the same
stationary witness after reindexing. No generic-position assumption is used. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Outer
open Quadratic Set Sample
open Classical

variable {ι : Type*} {d : Data ι} {s t F : Finset ι} {i : ι} {a m : ℕ}

variable [Fintype ι] {keep draw : ℕ → Finset ι}

structure Run (d : Data ι) (m a : ℕ) (keep draw : ℕ → Finset ι) : Prop where
  empty : keep 0 = ∅
  chosen : ∀ k, draw k ∈ choices ι m
  accepted : ∀ k, Good d (keep k) (draw k) a
  update : ∀ k, keep (k+1) = advance d (keep k) (draw k)

theorem runs (hp : Parameters (Fintype.card ι) m a) (d : Data ι) :
    ∃ keep draw, Run d m a keep draw := by
  choose pick hs ha using available hp d
  let keep := fun k => Nat.rec (motive := fun _ => Finset ι) ∅
    (fun _ F => advance d F (pick F)) k
  exact ⟨keep,fun k => pick (keep k),rfl,fun _ => hs _,fun _ => ha _,fun _ => rfl⟩

variable [Nonempty ι] {g : Fin 4 → ι}

theorem levels (hm : 0 < m) (h : Run d m a keep draw) (hg : score d g = score d id)
    (j : ℕ) : Level g a (keep j) := by
  induction j with
  | zero => rw [h.empty]; exact initial_level _ _
  | succ k ih =>
    rw [h.update]
    exact maintained hg (present hm (h.chosen k)) (h.accepted k) ih

theorem size_bound (hm : 0 < m) (h : Run d m a keep draw) (j : ℕ) :
    (keep j ∪ draw j).card ≤ 4*a + m := by
  obtain ⟨g,hg⟩ := Sample.compressed d id
  exact subproblem_size (levels hm h (g := g) hg j) (h.chosen j)

theorem five (hm : 0 < m) (h : Run d m a keep draw) :
    ∃ j < 5, violations d (keep j ∪ draw j) = ∅ := by
  obtain ⟨g,hg⟩ := Sample.compressed d id
  by_contra! fail
  have he (j : ℕ) (hj : j ≤ 5) : missing g (keep j) + j ≤ 4 := by
    induction j with
    | zero => rw [h.empty,add_zero]; exact initial g
    | succ j ih =>
      have hi := ih (by omega)
      have hv := Finset.nonempty_iff_ne_empty.mpr (fail j (by omega))
      have hh := exists_hit (g := g) hg (present hm (h.chosen j)) hv
      rw [h.update]
      omega
  have hh := he 5 le_rfl
  omega

theorem certified {K : Subfield ℝ} (hk : Input K d.t d.τ d.σ d.p d.q d.A)
    (hm : 0 < m) (h : Run d m a keep draw) :
    ∃ j < 5,
      let s := keep j ∪ draw j
      0 < s.card ∧ s.card ≤ 4*a+m ∧
      ∃ u r w, Stationary (Sample.rows d (sites s)) u r w ∧
        Stationary (width d.t d.τ d.σ d.p d.q d.A) u r (reindex (embed (sites s)) w) ∧
        u ∈ K ∧ quoteOver K r ∧ weightOver K w ∧
        ((∃ v, Strict (sensor d.t d.τ d.σ d.p d.q d.A) v) ↔ 0 < u) := by
  obtain ⟨j,hj,hs⟩ := five hm h
  let s := keep j ∪ draw j
  have he : s.Nonempty := present hm (h.chosen j)
  letI : NeZero s.card := ⟨Finset.card_ne_zero.mpr he⟩
  obtain ⟨u,r,w,hw,hu,hr,hK⟩ := peak_over (subinput (sites s) hk) d.pos
  have hf := solve he hs hw
  exact ⟨j,hj,Finset.card_pos.mpr he,size_bound hm h j,u,r,w,hw,hf,hu,hr,hK,decision d.pos hf⟩

end Kasumi.Impact.Envelope.Blocking.Outer
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.runs
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.levels
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.size_bound
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.five
#print axioms Kasumi.Impact.Envelope.Blocking.Outer.certified
