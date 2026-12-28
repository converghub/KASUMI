import Recovery
import Flow

noncomputable section
namespace Kasumi
open OrderLaw.Oracle (Reads path)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : Net V E} {A : Finset V} {err : V → ℝ} {k : ℕ} {D : ℝ}

/-- The set S is chosen before the target A. This order of quantifiers
also covers a single observation policy for a family of section fluxes. -/
theorem common_path {T : Type} {alg : (V → ℝ) → T}
    (ha : Reads k alg) (G : Net V E) (he : ∀ i, 0 ≤ err i) :
    ∃ S : Finset V, S.card ≤ k ∧ ∀ A : Finset V,
      ∃ (B : Finset V) (f : E → ℝ) (z : V → ℝ), diff A B ⊆ S ∧ Report G err f z ∧ Report G err (-f) (-z) ∧
        alg z = alg (-z) ∧ total A (div G f) = price G A B err ∧
        total A (div G (-f)) = - price G A B err := by
  obtain ⟨S,hs,hp⟩ := path ha 0
  refine ⟨S,hs,fun A => ?_⟩
  obtain ⟨B,f,hsub,hf,hsmall,heq⟩ := blind_flux G A S err he
  obtain ⟨z,hz,hzero⟩ := invisible he hf hsmall
  obtain ⟨hn,hop⟩ := reverse_report hz
  exact ⟨B,f,z,hsub,hz,hn,(hp z hzero).trans (hp (-z)
    (fun i hi => by simp [hzero i hi])).symm,heq,by rw [hop,heq]⟩

theorem can_iff (he : ∀ i, 0 ≤ err i) :
    Can G A err k D ↔ ∃ B, (diff A B).card ≤ k ∧ price G A B err ≤ D := by
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨S,hs,hw⟩ := common_path ha G he
    obtain ⟨B,f,z,hsub,hz,hn,heq,hp,hm⟩ := hw A
    have h1 := (abs_le.mp (h f z hz)).2
    have h2 := (abs_le.mp (h (-f) (-z) hn)).1
    rw [hp,heq] at h1
    rw [hm] at h2
    exact ⟨B,(Finset.card_le_card hsub).trans hs,by linarith only [h1,h2]⟩
  · rintro ⟨B,hk,hd⟩
    exact price_attainable G A B err hk hd

/-- Nonlinear, adaptive and early-stopping estimators are all included. -/
theorem minimax (G : Net V E) (A : Finset V) (he : ∀ i, 0 ≤ err i) (k : ℕ) :
    ∃ B, (diff A B).card ≤ k ∧
      IsLeast {D | Can G A err k D} (price G A B err) := by
  let pool := Finset.univ.filter (fun B => (diff A B).card ≤ k)
  have mem (B : Finset V) : B ∈ pool ↔ (diff A B).card ≤ k := by simp [pool]
  obtain ⟨B,hB,hmin⟩ := Finset.exists_min_image pool (fun B => price G A B err)
    ⟨A,(mem A).mpr (by simp [diff])⟩
  have hk := (mem B).mp hB
  refine ⟨B,hk,price_attainable G A B err hk le_rfl,?_⟩
  intro D hD
  obtain ⟨C,hC,h⟩ := (can_iff he).mp hD
  exact (hmin C ((mem C).mpr hC)).trans h

theorem sign_iff (he : ∀ i, 0 ≤ err i) :
    (∃ a : (V → ℝ) → Bool, Reads k a ∧ ∀ f z, Report G err f z →
       (D ≤ total A (div G f) → a z = true) ∧ (total A (div G f) ≤ -D → a z = false)) ↔
       ∃ B, (diff A B).card ≤ k ∧ price G A B err < D := by
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨S,hs,hw⟩ := common_path ha G he
    obtain ⟨B,f,z,hsub,hz,hn,heq,hp,hm⟩ := hw A
    refine ⟨B,(Finset.card_le_card hsub).trans hs,lt_of_not_ge ?_⟩
    intro hle
    rw [(h f z hz).1 (hp.symm ▸ hle), (h (-f) (-z) hn).2 (by rw [hm]; exact neg_le_neg hle)] at heq
    contradiction
  · rintro ⟨B,hk,hd⟩
    refine ⟨fun z => if 0 < estimate A B z then true else false, ?_, ?_⟩
    · apply OrderLaw.Oracle.reads_on hk
      intro z z' hh
      have ht : estimate A B z = estimate A B z' := congrArg₂ (· - ·)
        (Finset.sum_congr rfl (fun i hi => hh i (Finset.mem_union_left _ hi)))
        (Finset.sum_congr rfl (fun i hi => hh i (Finset.mem_union_right _ hi)))
      rw [ht]
    · intro f z hz
      obtain ⟨lo,hi⟩ := abs_le.mp (estimate_error A B hz)
      constructor
      · intro h; exact if_pos (by linarith only [hi,hd,h] : 0 < estimate A B z)
      · intro h; exact if_neg (by linarith only [lo,hd,h] : ¬ 0 < estimate A B z)

end Kasumi
#print axioms Kasumi.minimax
#print axioms Kasumi.can_iff
#print axioms Kasumi.sign_iff
#print axioms Kasumi.common_path
