import FreeLate
import FreeSparseFlow

/-! An exact, sparse long-horizon obstruction. There is one fixed
pair across the entire requested finite window, even after the observer
learns the graph and all the prescribed side histories. -/
noncomputable section
namespace Kasumi.Thermal.Free
open Finset PhaseAffine
open StiffPhase (EOS)

variable {I J : Type*} [Fintype I] [Fintype J] {L p q : I → ℝ}
  {r B S H : ℝ} {m s : ℕ} {t : J → ℝ}

theorem order_cover (hB : 0 < B) (hL : ∀ i, L i ∈ Set.Ioo 0 B)
    (hi : Fintype.card I ≤ m+2) :
    ∃ A : Fin (m+2) → ℝ, (∀ i, A i ∈ Set.Ioo 0 B) ∧ StrictMono A ∧
      ∃ e : I → Fin (m+2), A ∘ e = L := by
  classical
  let U := Set.Ioo 0 B
  letI : Infinite U := (Set.Ioo_infinite hB).to_subtype
  let z := fun i => (⟨L i,hL i⟩ : U)
  obtain ⟨F,hF,hc⟩ := Infinite.exists_superset_card_eq (univ.image z) (m+2)
    (card_image_le.trans (by simpa using hi))
  let a := F.orderEmbOfFin hc
  have h (i) : z i ∈ Set.range a := by
    rw [range_orderEmbOfFin]
    exact hF (mem_image_of_mem z (mem_univ i))
  choose e he using h
  exact ⟨fun i => (a i).val,fun i => (a i).property,fun _ _ h => a.strictMono h,
    e,funext fun i => congrArg Subtype.val (he i)⟩

/-- Replace the two laws by sparse extremizers without shrinking any
of their gaps. The catalogue may require padding for repeated rates. -/
theorem sparse_window (hB : 0 < B) (hs : m+2 ≤ 2*s) (ht : ∀ j, 0 ≤ t j)
    (hm : (times t).card = m) (hi : Fintype.card I ≤ m+2)
    (hL : ∀ i, L i ∈ Set.Ioo 0 B) (hp : Prob p) (hq : Prob q)
    (he : ∀ j, signal L p (t j) = signal L q (t j))
    (hw : ∀ T ∈ Set.Icc S H, 2*r < |signal L p T - signal L q T|) :
    ∃ A : Fin (m+2) → ℝ, (∀ i, A i ∈ Set.Ioo 0 B) ∧ StrictMono A ∧
      ∃ F G, Sparse s (Set.range A) F ∧ Sparse s (Set.range A) G ∧
        (∀ j, F (t j) = G (t j)) ∧ ∀ T ∈ Set.Icc S H, 2*r < |F T - G T| := by
  obtain ⟨A,hA,ha,e,hc⟩ := order_cover hB hL hi
  obtain ⟨a,ha',h₁⟩ := shift_catalogue A e hp
  obtain ⟨b,hb',h₂⟩ := shift_catalogue A e hq
  rw [hc] at h₁ h₂
  obtain ⟨u,v,_,_,hu,hv,he',_,hmax⟩ :=
    sparse_schedule_pair (D:=Set.range A) (fun i => ⟨i,rfl⟩) ha hs ht hm
  refine ⟨A,hA,ha,_,_,hu,hv,he',fun T hT => ?_⟩
  have hd := hmax (fun i => response (A i) T) a b ha' hb' (fun j => by
    change |signal A a (t j) - signal A b (t j)| ≤ 2 * 0
    rw [h₁,h₂,he,sub_self,abs_zero,mul_zero])
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at hd
  apply lt_of_lt_of_le _ hd
  change 2*r < |signal A a T - signal A b T|
  rw [h₁,h₂]
  exact hw T hT

/-- Even the smallest active mode budget for which identification can
fail allows almost the full unit gap, for as long as prescribed. -/
theorem late_flows (ht : ∀ j, 0 ≤ t j) (hm : (times t).card = m)
    (hs : m+2 ≤ 2*s) (hB : 0 < B) (hr : 0 ≤ r) (hr' : r < 1/2) :
    ∃ S : ℝ, 0 < S ∧ ∀ H : ℝ, S ≤ H →
      ∃ (A : Fin (m+2) → ℝ) (k : Graph (Fin (m+2))),
        (∀ i, A i ∈ Set.Ioo 0 B) ∧ StrictMono A ∧ Design A k ∧
        ∀ (g : Phase (Fin (m+2)) → EOS) (M : ℝ), (∀ i, (g i).cv = 1) → 0 ≤ M →
          ∃ u v, SparseFlow s A g M k u ∧ SparseFlow s A g M k v ∧ read g u = read g v ∧
            (∀ x j, cumulative k u x (t j) = cumulative k v x (t j)) ∧
            ∀ x, ∀ T ∈ Set.Icc S H, 2*r < |cumulative k u x T - cumulative k v x T| := by
  obtain ⟨w,_,_,_,hc⟩ := positive_schedule ht hm
  obtain ⟨S,hS,h⟩ := window w hB hr hr'
  refine ⟨S,hS,fun H hH => ?_⟩
  obtain ⟨L,p,q,hL,hp,hq,he,hw⟩ := h H hH
  have he' (j) : signal L p (t j) = signal L q (t j) := by
    rcases hc j with h₀ | ⟨i,h₀⟩
    · simp [h₀,signal,dot,response_zero]
    · rw [← h₀,he]
  obtain ⟨A,hA,ha,F,G,hF,hG,hdata,hgap⟩ :=
    sparse_window hB hs ht hm (by simp [Budget]) hL hp hq he' hw
  obtain ⟨k,hk⟩ := design A (fun i => (hA i).1)
  refine ⟨A,k,hA,ha,hk,fun g M hg hM => ?_⟩
  obtain ⟨u,v,hu,hv,hd,hc'⟩ := sparse_twins hk hg hM hF hG
  refine ⟨u,v,hu,hv,hd,fun x j => ?_,fun x T hT => ?_⟩
  · rw [(hc' x _ (ht j)).1,(hc' x _ (ht j)).2,hdata]
  have h₀ := hS.le.trans hT.1
  rw [(hc' x T h₀).1,(hc' x T h₀).2]
  exact hgap T hT

/-- The constant midpoint is always available on the normalized class. -/
theorem half (t ε : J → ℝ) {T : ℝ} (ht : 0 ≤ T) :
    Covers t ε T (1/2) (1/2) 0 := by
  intro l hl
  have h : -2*l*T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hl) ht
  simp only [response,Pi.zero_apply,zero_mul,abs_zero,sum_const_zero,add_zero,abs_le]
  constructor <;> linarith [Real.exp_pos (-2*l*T),Real.exp_le_one_iff.mpr h]

end Kasumi.Thermal.Free
#print axioms Kasumi.Thermal.Free.order_cover
#print axioms Kasumi.Thermal.Free.sparse_window
#print axioms Kasumi.Thermal.Free.late_flows
#print axioms Kasumi.Thermal.Free.half
