import ImpactBlockingRange

/-! At a positive peak inside the price domain, a uniquely active upper reading
touches every optimal predictor from below in a whole neighborhood. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

open Filter
open scoped Topology

variable {w : Weights (Cut ι)} {i j : ι} {g : Quote → ℝ}

theorem low_cont (t τ σ : ℝ) (A : ι → Reading) (i : ι) :
    Continuous (fun s => low t τ σ A s i) := by
  simp only [low,eval,normSq]
  fun_prop

theorem high_cont (t τ σ : ℝ) (A : ι → Reading) (j : ι) :
    Continuous (fun s => high t τ σ A s j) := by
  simp only [high,eval,normSq]
  fun_prop

variable [Finite ι] [Nonempty ι]

theorem attained (ht : 0 < t) (h : Stationary (width t τ σ p q A) u r w)
    (hm : Minima t τ σ A r i j) :
    low t τ σ A r i + high t τ σ A r j = u := by
  obtain ⟨hx,hy,hz⟩ := (closed_width hm).mp h.feasible
  have he := drop ht h ((closed_width hm).mpr ⟨hx,hy,le_rfl⟩)
  exact le_antisymm (sub_nonneg.mp ((mul_nonneg ht.le (Quadratic.norm_nonneg _)).trans he)) hz

theorem touches (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : FitsTable t A) (hn : pair τ σ ∉ range (site ∘ A))
    (h : Stationary (width t τ σ p q A) u r w) (hu : 0 < u)
    (hx : p < r.1) (hy : q < r.2) (hm : Minima t τ σ A r i j)
    (hg : Risk t τ σ p q A g (u/2)) :
    g r = high t τ σ A r j - u/2 := by
  have he := attained ht h hm
  obtain ⟨h1,h2⟩ := (risk_iff ht hp hq ha hn).mp hg r i j hm hx hy (he.symm ▸ hu)
  linarith

omit [Nonempty ι] in
theorem unique_nearby (h : ∀ k, j ≠ k → high t τ σ A r j < high t τ σ A r k) :
    ∀ᶠ s in 𝓝 r, ∀ k, high t τ σ A s j ≤ high t τ σ A s k := by
  apply eventually_all.mpr
  intro k
  by_cases hk : j = k
  · subst k
    exact Eventually.of_forall (fun _ => le_rfl)
  have he : ∀ᶠ s in 𝓝 r, 0 < high t τ σ A s k - high t τ σ A s j :=
    ((high_cont t τ σ A k).sub (high_cont t τ σ A j)).continuousAt.eventually
      (lt_mem_nhds (sub_pos.mpr (h k hk)))
  exact he.mono (fun _ hs => (sub_pos.mp hs).le)

theorem tangent_bound (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : FitsTable t A) (hn : pair τ σ ∉ range (site ∘ A))
    (h : Stationary (width t τ σ p q A) u r w) (hu : 0 < u)
    (hx : p < r.1) (hy : q < r.2) (hm : Minima t τ σ A r i j)
    (hj : ∀ k, j ≠ k → high t τ σ A r j < high t τ σ A r k)
    (hg : Risk t τ σ p q A g (u/2)) :
    ∀ᶠ s in 𝓝 r, high t τ σ A s j - u/2 ≤ g s := by
  have he := attained ht h hm
  have hw : ∀ᶠ s in 𝓝 r, ∀ k, 0 < low t τ σ A s k + high t τ σ A s j := by
    apply eventually_all.mpr
    intro k
    exact ((low_cont t τ σ A k).add (high_cont t τ σ A j)).continuousAt.eventually
      (lt_mem_nhds (by simpa using
        (show 0 < low t τ σ A r k + high t τ σ A r j by linarith [hm.left k])))
  filter_upwards [unique_nearby hj,hw,continuous_fst.continuousAt.eventually (lt_mem_nhds hx),
    continuous_snd.continuousAt.eventually (lt_mem_nhds hy)] with s hs ht' h1 h2
  obtain ⟨k,hk⟩ := minimum (low t τ σ A s)
  exact ((risk_iff ht hp hq ha hn).mp hg s k j ⟨hk,hs⟩ h1 h2 (ht' k)).1

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.low_cont
#print axioms Kasumi.Impact.Envelope.Blocking.high_cont
#print axioms Kasumi.Impact.Envelope.Blocking.attained
#print axioms Kasumi.Impact.Envelope.Blocking.touches
#print axioms Kasumi.Impact.Envelope.Blocking.unique_nearby
#print axioms Kasumi.Impact.Envelope.Blocking.tangent_bound
