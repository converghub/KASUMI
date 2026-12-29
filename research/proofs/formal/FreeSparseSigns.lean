import FreeSparse

/-! A local sign test for a sampled exponential sum. For adjacent rates
one can remove every other rate, one at a time, by Rolle's theorem.
Neither a regular grid nor an assumption on the signs is needed. -/
noncomputable section
namespace Kasumi.Thermal.Free
open Finset PhaseAffine

/-- With one fewer zero than there are terms, coefficients at two
neighbouring exponents cannot share the same strict sign. -/
theorem neighbour {I : Type*} {S : Finset I} {i j : I} {n : ℕ}
    {c L : I → ℝ} {x : Fin n → ℝ} (hx : StrictMono x) (hs : S.card = n+1)
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hout : ∀ k ∈ S, k ≠ i → k ≠ j → 0 < (L i-L k)*(L j-L k))
    (hz : ∀ u, ∑ k ∈ S, c k * Real.exp (L k * x u) = 0) :
    c i * c j ≤ 0 := by
  classical
  induction n generalizing S L c with
  | zero =>
    have h : ({i,j} : Finset I) ⊆ S := by
      intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl <;> assumption
    have h' := card_le_card h
    rw [card_pair hne,hs] at h'
    omega
  | succ n ih =>
    by_cases ha : ∃ a ∈ S, a ≠ i ∧ a ≠ j
    · obtain ⟨a,ha,h₁,h₂⟩ := ha
      let d := fun k => L k-L a
      let f := fun t : ℝ => ∑ k ∈ S, c k * Real.exp (d k * t)
      let g := fun t : ℝ => ∑ k ∈ S, c k * d k * Real.exp (d k * t)
      have hder (t : ℝ) : HasDerivAt f (g t) t := by
        refine HasDerivAt.sum (u:=S) (A:=fun k t => c k * Real.exp (d k*t))
          (A':=fun k => c k * d k * Real.exp (d k*t)) (fun k _ => ?_)
        convert (((hasDerivAt_id' t).const_mul (d k)).exp.const_mul (c k)) using 1
        ring
      have hnorm (u) : f (x u) = 0 := by
        have e := congrArg (fun r => r / Real.exp (L a * x u)) (hz u)
        simpa [f,d,sub_mul,Real.exp_sub,div_eq_mul_inv,sum_mul,mul_assoc] using e
      obtain ⟨y,hy,hy'⟩ := interlacing hx hder hnorm
      have hr (u) : ∑ k ∈ S.erase a, c k * d k * Real.exp (d k * y u) = 0 := by
        refine Eq.trans (sum_subset (erase_subset a S) ?_) (hy' u)
        intro k hk hk'
        have he : k = a := Classical.byContradiction fun h => hk' (mem_erase.mpr ⟨h,hk⟩)
        simp [d,he]
      have hs' : (S.erase a).card = n+1 := by rw [card_erase_of_mem ha,hs]; omega
      have ho (k) (hk : k ∈ S.erase a) (hi' : k ≠ i) (hj' : k ≠ j) :
          0 < (d i-d k)*(d j-d k) := by
        simpa [d] using hout k (mem_of_mem_erase hk) hi' hj'
      have he := ih hy hs' (mem_erase.mpr ⟨h₁.symm,hi⟩) (mem_erase.mpr ⟨h₂.symm,hj⟩) ho hr
      rw [mul_mul_mul_comm] at he
      exact nonpos_of_mul_nonpos_left he (hout a ha h₁ h₂)
    · have he : S = {i,j} := by
        ext k
        simp only [mem_insert,mem_singleton]
        constructor
        · intro hk
          exact or_iff_not_imp_left.mpr fun h => Classical.byContradiction fun h' => ha ⟨k,hk,h,h'⟩
        · rintro (rfl|rfl) <;> assumption
      have e := hz 0
      rw [he,sum_pair hne] at e
      by_contra! h
      rcases mul_pos_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact (add_pos (mul_pos h₁ (Real.exp_pos _)) (mul_pos h₂ (Real.exp_pos _))).ne' e
      · exact (add_neg (mul_neg_of_neg_of_pos h₁ (Real.exp_pos _))
          (mul_neg_of_neg_of_pos h₂ (Real.exp_pos _))).ne e

/-- Two probability laws maximizing the gap of a box-bounded functional
cannot overlap. -/
theorem disjoint_box {I : Type*} [Fintype I] {p q f : I → ℝ} (hp : Prob p)
    (hq : Prob q) (hf : ∀ i, |f i| ≤ 1) (he : dot p f - dot q f = 2) :
    ∀ i, p i ≠ 0 → q i = 0 := by
  have hlo (i) : q i * (-1) ≤ q i * f i :=
    mul_le_mul_of_nonneg_left (abs_le.mp (hf i)).1 (hq.1 i)
  have hhi (i) : p i * f i ≤ p i * 1 :=
    mul_le_mul_of_nonneg_left (abs_le.mp (hf i)).2 (hp.1 i)
  have h (i) (_ : i ∈ univ) : p i * f i - q i * f i ≤ p i + q i :=
    by linarith only [hlo i,hhi i]
  have eq := (sum_eq_sum_iff_of_le h).mp (by
    rw [sum_sub_distrib,sum_add_distrib,hp.2,hq.2]
    unfold dot at he
    linarith only [he])
  intro i hi
  have he' : p i * (f i - 1) = 0 := by linarith only [eq i (mem_univ i),hlo i,hhi i]
  have hfi := sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left hi)
  have e := eq i (mem_univ _)
  rw [hfi] at e
  linarith only [e]

variable {s m : ℕ} {D : Set ℝ}
  {t : Fin m → ℝ} {L p q : Fin (m+2) → ℝ}

/-- Group ordered rates into consecutive pairs. A common observation
forces one of the two nonnegative laws to use at most one slot per pair
if their supports are disjoint. -/
theorem sparse_slots (hL : ∀ i, L i ∈ D) (hl : StrictMono L) (hn : m+2 ≤ 2*s)
    (ht : ∀ j, 0 < t j) (hd : Function.Injective t)
    (hp : Prob p) (hq : Prob q) (hdis : ∀ i, p i ≠ 0 → q i = 0)
    (he : ∀ j, signal L p (t j) = signal L q (t j)) : Sparse s D (signal L p) := by
  classical
  let S := insert (0:ℝ) (univ.image t)
  have h0 : 0 ∉ univ.image t := by
    rintro hu
    obtain ⟨j,_,hj⟩ := mem_image.mp hu
    exact (ht j).ne' hj
  have hS : S.card = m+1 := by
    simp [S,card_insert_of_not_mem h0,card_image_of_injective _ hd]
  let c := fun k => p k - q k
  let d := fun k => -2 * L k
  have hz (x : ℝ) (hx : x ∈ S) : ∑ k, c k * Real.exp (d k * x) = 0 := by
    rcases mem_insert.mp hx with rfl | h
    · simp [c,sum_sub_distrib,hp.2,hq.2]
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    have hj := he j
    simp only [signal,dot,response,mul_sub,mul_one,sum_sub_distrib,hp.2,hq.2] at hj
    simp only [c,d,sub_mul,sum_sub_distrib]
    linarith only [hj]
  have hrev : StrictAnti d :=
    fun _ _ hik => mul_lt_mul_of_neg_left (hl hik) (by norm_num : (-2:ℝ) < 0)
  apply sparse_separated hL hp hn
  intro i j hi hj h
  by_contra hne
  have hout (k) (_ : k ∈ univ) (hki : k ≠ i) (hkj : k ≠ j) :
      0 < (d i-d k)*(d j-d k) := by
    have hk : (i < k ∧ j < k) ∨ (k < i ∧ k < j) := by omega
    rcases hk with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact mul_pos (sub_pos.mpr (hrev h₁)) (sub_pos.mpr (hrev h₂))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hrev h₁)) (sub_neg.mpr (hrev h₂))
  have hu := neighbour (S.orderEmbOfFin hS).strictMono (by simp) (mem_univ i)
    (mem_univ j) hne hout (fun k => hz _ (S.orderEmbOfFin_mem hS k))
  have pos (k) (hk : p k ≠ 0) : 0 < c k := by
    simp only [c,hdis k hk,sub_zero]
    exact (hp.1 k).lt_of_ne hk.symm
  exact not_le_of_gt (mul_pos (pos i hi) (pos j hj)) hu

/-- On any ordered catalogue of `m+2` arbitrary rates, the same
simultaneously extremal pair as in the unrestricted finite problem can
be described with at most `s` active rates per curve. -/
theorem sparse_frontier (hL : ∀ i, L i ∈ D) (hl : StrictMono L) (hn : m+2 ≤ 2*s)
    (ht : ∀ j, 0 < t j) (hd : Function.Injective t) :
    ∃ p q, Prob p ∧ Prob q ∧ Sparse s D (signal L p) ∧ Sparse s D (signal L q) ∧
      (∀ j, signal L p (t j) = signal L q (t j)) ∧
      (∀ T : ℝ, 0 < T → (∀ j, t j ≠ T) → signal L p T ≠ signal L q T) ∧
      (∀ f, PairBound (fun j i => response (L i) (t j)) 0 f (|dot p f - dot q f|/2)) := by
  obtain ⟨p,q,hp,hq,he,hnew,hbest⟩ := frontier hl.injective ht hd (by simp)
  obtain ⟨u,v,f,hu,hv,he',hf,hbox⟩ :=
    box_witness (fun j i => response (L i) (t j)) (by simp)
  have hbig := hbest f u v hu hv (fun j => by rw [he' j,sub_self,abs_zero]; simp)
  rw [hf,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_div_cancel₀ _ two_ne_zero] at hbig
  have hsep : ∀ i, p i ≠ 0 → q i = 0 := by
    obtain ⟨hp₁,hp₂⟩ := abs_le.mp (box_bound hp hbox)
    obtain ⟨hq₁,hq₂⟩ := abs_le.mp (box_bound hq hbox)
    rw [le_abs] at hbig
    rcases hbig with h | h
    · exact disjoint_box hp hq hbox (by linarith)
    · have h' := disjoint_box hq hp hbox (by linarith)
      exact fun i hi => Classical.byContradiction fun hi' => hi (h' i hi')
  have hsep' : ∀ i, q i ≠ 0 → p i = 0 :=
    fun i hi => Classical.byContradiction fun hi' => hi (hsep i hi')
  exact ⟨p,q,hp,hq,sparse_slots hL hl hn ht hd hp hq hsep he,
    sparse_slots hL hl hn ht hd hq hp hsep' (fun j => (he j).symm),he,hnew,hbest⟩

end Kasumi.Thermal.Free
#print axioms Kasumi.Thermal.Free.neighbour
#print axioms Kasumi.Thermal.Free.disjoint_box
#print axioms Kasumi.Thermal.Free.sparse_slots
#print axioms Kasumi.Thermal.Free.sparse_frontier
