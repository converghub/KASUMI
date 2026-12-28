import DeepFloorWeights

noncomputable section
namespace Kasumi.Grid.Deep
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Extra.Multi
open OrderLaw.Oracle (Reads)
variable {I V : Type} [DecidableEq I] {p q k m : ℕ} {u : ℝ}


def reading (f : I → ℝ) (b : ℝ) (A : Finset I) := b+∑ i ∈ A, f i

def weigh (f : I → ℝ) (b : ℝ) (q : ℕ) (U : Finset I) (a : Finset I → ℝ) (r : Row) :=
  (r.w:ℝ)*mass U (q+r.x) (fun A => |reading f b A - a A|)

theorem constant (U : Finset I) (f : I → ℝ) (q : ℕ) (b z : ℝ) (s : Book)
    (a : Finset I → ℝ) (ha : ∀ A, a A = z) (hu : ∑ i ∈ U, f i = u*U.card) :
    Multi.total (payment u 0 (z-b-u*q)) (sample U.card q s) ≤
      Multi.total (weigh f b q U a) s := by
  induction s with
  | nil => exact le_rfl
  | cons r s ih =>
    simp only [Multi.total,sample,List.map_cons] at ih ⊢
    refine add_le_add ?_ ih
    have h := jensen U (q+r.x) f u (z-b) hu
    rw [show u*(q+r.x:ℕ)-(z-b) = target u 0 r.x - (z-b-u*q) by
      unfold target; push_cast; ring] at h
    have he (A : Finset I) : (∑ i ∈ A, f i)-(z-b) = reading f b A-a A := by
      rw [ha,reading]; ring
    simp_rw [he] at h
    simpa only [payment,weigh,Nat.cast_mul,mul_assoc] using
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) r.w)

theorem branch (U : Finset I) (f : I → ℝ) (q : ℕ) (b : ℝ) (s : Book)
    {i : I} (hi : i ∈ U) (a g h : Finset I → ℝ)
    (hg : ∀ A ⊆ U.erase i, a A = g A) (hh : ∀ A ⊆ U.erase i, a (insert i A) = h A) :
    Multi.total (weigh f b (q+1) U a) s =
      Multi.total (weigh f b (q+1) (U.erase i) g) s +
      Multi.total (weigh f (b+f i) q (U.erase i) h) s := by
  induction s with
  | nil => simp [Multi.total]
  | cons r s ih =>
    rw [Multi.total,Multi.total,Multi.total,ih,add_add_add_comm]
    congr 1
    unfold weigh
    rw [show q+1+r.x=q+r.x+1 by omega,← mul_add]
    congr 1
    have he := mass_insert (U.erase i) (by simp : i ∉ U.erase i)
      (q+r.x) (fun A => |reading f b A - a A|)
    rw [insert_erase hi] at he
    rw [he]
    apply congrArg₂ (·+·)
    · exact sum_congr rfl fun A hA => by dsimp; rw [hg A (mem_powersetCard.mp hA).1]
    refine sum_congr rfl fun A hA => ?_
    have hq := (mem_powersetCard.mp hA).1
    have hl : i ∉ A := fun hi => (mem_erase.mp (hq hi)).1 rfl
    dsimp
    rw [hh _ hq,reading,reading,sum_insert hl,add_assoc]

/-- Every possible unobserved population has mean coefficient at least u. -/
def Remains (U : Finset I) (f : I → ℝ) (k : ℕ) (u : ℝ) :=
  ∀ W ⊆ U, W.card+k=U.card → u*W.card ≤ ∑ i ∈ W, f i

theorem next (U : Finset I) (f : I → ℝ) (h : Remains U f (k+1) u)
    {i : I} (hi : i ∈ U) : Remains (U.erase i) f k u := by
  intro W hW hn
  refine h W (hW.trans (erase_subset _ _)) ?_
  rw [card_erase_of_mem hi] at hn
  have ht := card_pos.mpr (show U.Nonempty from ⟨i,hi⟩)
  omega

theorem weighted_tree (U : Finset I) (f : I → ℝ) (b : ℝ) (s : Book) (t : ℕ → ℕ)
    (hn : k < U.card) (hq : k ≤ q)
    {a : (V → ℝ) → ℝ} (ha : Reads k a)
    {r : Finset I → V → ℝ} (hr : OneSign r) (hu : 0 ≤ u) (h : Remains U f k u) :
    u*posterior U.card q k s t ≤ Multi.total (weigh f b q U (fun A => a (r A))) s := by
  induction k generalizing q U a r t b with
  | zero =>
    rw [Reads] at ha
    rw [posterior_zero]
    let v := (∑ i ∈ U, f i) / U.card
    have hn' : (0:ℝ) < U.card := by exact_mod_cast hn
    have hv : u ≤ v := (le_div_iff₀ hn').mpr (h U (by rfl) (by simp))
    refine le_trans (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)) ?_
    refine (credit_le (hu.trans hv) 0 (t 0) _ (a 0-b-v*q)).trans ?_
    exact constant U f q b (a 0) s _ (fun A => ha _ _) (div_mul_cancel₀ _ hn'.ne').symm
  | succ k ih =>
    obtain ⟨i,hi,g,d,hg,hd,h₀,h₁⟩ := split_step ha hr (card_pos.mp (by omega : 0 < U.card))
    have hn' : U.card = (U.erase i).card+1 := by rw [card_erase_of_mem hi]; omega
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    rw [hn',posterior_step,Nat.cast_add,mul_add,
      branch U f q b s hi (fun A => a (r A)) (fun A => g (r A))
        (fun A => d (r (insert i A))) h₀ h₁]
    have hh := next U f h hi
    exact add_le_add (ih _ _ _ (by omega) (by omega) hg hr hh)
      (ih _ _ _ (by omega) (by omega) hd (hr.fix i) hh)

end Kasumi.Grid.Deep
#print axioms Kasumi.Grid.Deep.weighted_tree
