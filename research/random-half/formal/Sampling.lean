import SignedBand
import LinearRule
import Risk

/-! Sampling without replacement on a known slab. A generic upper
certificate uses integer counts and applies to real observations. -/
noncomputable section
namespace Kasumi.Band
open Finset OrderLaw.Oracle
variable {V : Type} [DecidableEq V]

theorem signed_worst (A : Finset V) (W : Finset (Finset V)) (r : V → ℝ)
    (a : ℝ) (u : ℕ) (hu : A.card ≤ 2*u) (hW : ∀ S ∈ W, S ⊆ A)
    (hr : ∀ i ∈ A, |r i| ≤ 1) (ht : |total A r| ≤ 2*(u:ℝ)-A.card) :
    ∃ P ⊆ A, A.card ≤ 2*P.card ∧ P.card ≤ u ∧
      (∑ S ∈ W, |total A r - a * total S r|) ≤
       ∑ S ∈ W, |total A (signs P) - a * total S (signs P)| := by
  let d : Finset V → ℝ := fun S => if 0 ≤ total A r - a * total S r then 1 else -1
  let c (i : V) := ∑ S ∈ W, (d S - if i ∈ S then d S * a else 0)
  have hd (x : V → ℝ) : (∑ i ∈ A, c i * x i) =
      ∑ S ∈ W, d S * (total A x - a * total S x) := by
    unfold c
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun S hS => ?_
    simp only [sub_mul,ite_mul,zero_mul,sum_sub_distrib, ← mul_sum]
    rw [sum_ite_mem _ S (fun i => d S * a * x i), inter_eq_right.mpr (hW S hS), ← mul_sum]
    unfold total
    ring
  obtain ⟨P,hP,hl,hh,he⟩ := support A c r u hu hr ht
  refine ⟨P,hP,hl,hh,?_⟩
  rw [hd,hd] at he
  refine le_trans ?_ ((he.trans (abs_sum_le_sum_abs _ _)).trans ?_)
  · refine sum_le_sum fun S _ => ?_
    unfold d
    split
    · rename_i h; rw [abs_of_nonneg h,one_mul]
    · rename_i h; rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
  · refine sum_le_sum fun S _ => ?_
    rw [abs_mul]
    have h : |d S| = 1 := by unfold d; split <;> simp
    rw [h,one_mul]

theorem fiber_size (A P : Finset V) (hP : P ⊆ A) (k j : ℕ) (hj : j ≤ k) :
    ((powersetCard k A).filter fun S => (S ∩ P).card = j).card =
      P.card.choose j * (A.card - P.card).choose (k-j) := by
  have hsub : (A \ P).card = A.card - P.card := by
    have := card_sdiff_add_card_eq_card hP
    omega
  rw [← hsub,← card_powersetCard,← card_powersetCard,← card_product]
  have extend (S : Finset V) : S \ P ∪ S ∩ P = S := by
    ext i
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  refine card_bij (fun S _ => (S ∩ P, S \ P)) ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter,mem_powersetCard] at hS
    simp only [mem_product,mem_powersetCard]
    have hc := card_sdiff_add_card_inter S P
    refine ⟨⟨inter_subset_right,hS.2⟩,⟨?_,by omega⟩⟩
    exact fun i hi => mem_sdiff.mpr ⟨hS.1.1 (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
  · intro S _ T _ h
    rw [← extend S,← extend T,(Prod.mk.inj h).1,(Prod.mk.inj h).2]
  · rintro ⟨U,L⟩ h
    simp only [mem_product,mem_powersetCard] at h
    obtain ⟨⟨hU,hu⟩,hL,hl⟩ := h
    have hd : Disjoint U L := disjoint_left.mpr fun i hi hj =>
      (mem_sdiff.mp (hL hj)).2 (hU hi)
    have hs : U ∪ L ⊆ A := union_subset (hU.trans hP) (hL.trans sdiff_subset)
    have he : (U ∪ L) ∩ P = U := by
      ext i
      simp only [mem_inter,mem_union]
      exact ⟨fun h => h.1.resolve_right fun hi => (mem_sdiff.mp (hL hi)).2 h.2,
        fun hi => ⟨Or.inl hi,hU hi⟩⟩
    have hf : (U ∪ L) \ P = L := by
      ext i
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_left fun hi => h.2 (hU hi),
        fun hi => ⟨Or.inr hi,(mem_sdiff.mp (hL hi)).2⟩⟩
    refine ⟨U ∪ L,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs,?_⟩,by rw [he,hu]⟩,
      Prod.ext he hf⟩
    rw [card_union_of_disjoint hd,hu,hl]
    omega

/-- Sum of all absolute losses, with multiplicities. -/
def hyper (N k p : ℕ) (a : ℝ) : ℝ :=
  ∑ j ∈ range (k+1),
    (↑(p.choose j * (N-p).choose (k-j)) : ℝ) *
      |(2*(p:ℝ)-N) - a * (2*(j:ℝ)-k)|

theorem sign_hyper (A P : Finset V) (hP : P ⊆ A) (k : ℕ) (a : ℝ) :
    (∑ S ∈ powersetCard k A, |total A (signs P) - a * total S (signs P)|) =
      hyper A.card k P.card a := by
  have hs : ∀ S ∈ powersetCard k A, (S ∩ P).card ∈ range (k+1) := by
    intro S hS
    have h := card_le_card (inter_subset_left : S ∩ P ⊆ S)
    rw [(mem_powersetCard.mp hS).2] at h
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  rw [← sum_fiberwise_of_maps_to (g := fun S => (S ∩ P).card) hs,hyper]
  refine sum_congr rfl fun j hj => ?_
  rw [← fiber_size A P hP k j (Nat.le_of_lt_succ (mem_range.mp hj)),← nsmul_eq_mul,
    ← sum_const]
  refine sum_congr rfl fun S hS => ?_
  obtain ⟨hs,he⟩ := mem_filter.mp hS
  rw [signs_total,signs_total,inter_eq_right.mpr hP,he,(mem_powersetCard.mp hs).2]

variable {E : Type} [Fintype E]

theorem uniform_subset {G : Net V E} {A : Finset V} {k : ℕ} {a D : ℝ}
    (hk : k ≤ A.card) (h : ∀ r, Input G r →
        (∑ S ∈ powersetCard k A, |total A r - a * total S r|) ≤
          (A.card.choose k : ℝ) * D) : LinearCan G A k D := by
  let W := powersetCard k A
  have hn : 0 < (W.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (powersetCard_nonempty.mpr hk))
  refine ⟨↥W,inferInstance,fun _ => (W.card:ℝ)⁻¹,
    fun S r => a * total S.val r,fun _ => inv_nonneg.mpr hn.le,?_,?_,
    fun S => (LinearRule.total S.val).mul a,?_⟩
  · rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
    exact mul_inv_cancel₀ hn.ne'
  · intro S
    apply reads_on (s := S.val) (mem_powersetCard.mp S.property).2.le
    exact fun _ _ he => congrArg (a * ·) (sum_congr rfl he)
  · intro r hr
    unfold loss
    rw [← mul_sum,sum_coe_sort W (fun S => |total A r - a * total S r|),
      inv_mul_le_iff₀ hn]
    simpa only [W,card_powersetCard] using h r hr

theorem sample {G : Net V E} {A : Finset V} {k u : ℕ} {a D : ℝ}
    (hk : k ≤ A.card) (hu : A.card ≤ 2*u) (hcut : cut G A ≤ 2*(u:ℝ)-A.card)
    (h : ∀ p : ℕ, A.card ≤ 2*p → p ≤ u →
      hyper A.card k p a ≤ (A.card.choose k : ℝ) * D) : LinearCan G A k D := by
  refine uniform_subset (a := a) hk ?_
  rintro r ⟨⟨f,hf,rfl⟩,hr⟩
  obtain ⟨P,hP,hl,hh,he⟩ := signed_worst A (powersetCard k A) (div G f) a u hu
    (fun _ hs => (mem_powersetCard.mp hs).1) (fun i _ => hr i) ((cut_bound hf A).trans hcut)
  rw [sign_hyper _ _ hP] at he
  exact he.trans (h _ hl hh)

end Kasumi.Band
#print axioms Kasumi.Band.sample
