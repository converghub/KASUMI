import GeneralSlabRange

/-! Report-specific reconstruction. The estimate must satisfy the signs
and the reported total exactly. Membership of the estimate in the
uncertainty set is not required. -/
noncomputable section
namespace Kasumi.General.Recovery.Slab
open scoped Classical
open Finset

variable {ι : Type*} [Fintype ι]

def Recover (pos : ι → Prop) (lo hi : ι → ℝ) (T δ : ℝ) (b : ι → ℝ) : Prop :=
  ∃ a : ι → ℝ, (∑ i, a i) = T ∧
    ∀ x, Member lo hi T δ x → ∀ i, |a i - x i| ≤ b i ∧ (pos i → 0 ≤ a i)

def worst (lo hi : ι → ℝ) (T δ : ℝ) (a : ι → ℝ) (i : ι) :=
  max (high lo hi T δ i - a i) (a i - low lo hi T δ i)

variable {lo hi x : ι → ℝ} {T δ : ℝ}

theorem worst_bound (a : ι → ℝ) (i : ι) (hx : Member lo hi T δ x) :
    |a i - x i| ≤ worst lo hi T δ a i := by
  obtain ⟨l,u⟩ := marginal hx i
  apply abs_le.mpr
  unfold worst
  constructor
  · linarith only [u, le_max_left (high lo hi T δ i - a i) (a i - low lo hi T δ i)]
  · exact le_max_of_le_right (sub_le_sub_left l _)

theorem worst_attained (hc : Consistent lo hi T δ) (a : ι → ℝ) (i : ι) :
    ∃ x, Member lo hi T δ x ∧ |a i - x i| = worst lo hi T δ a i := by
  obtain ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := (attained_iff i).mp hc
  rcases le_total (high lo hi T δ i - a i) (a i - low lo hi T δ i) with h|h
  · refine ⟨u, hu, le_antisymm (worst_bound a i hu) ?_⟩
    rw [worst, max_eq_right h, eu]
    exact le_abs_self _
  refine ⟨v, hv, le_antisymm (worst_bound a i hv) ?_⟩
  rw [worst, max_eq_left h, ev, abs_sub_comm]
  exact le_abs_self _

theorem entries_iff (hc : Consistent lo hi T δ) (pos : ι → Prop) (b a : ι → ℝ) :
    (∀ x, Member lo hi T δ x → ∀ i, |a i - x i| ≤ b i ∧ (pos i → 0 ≤ a i)) ↔
    ∀ i, clipped pos (high lo hi T δ) b i ≤ a i ∧ a i ≤ low lo hi T δ i + b i := by
  constructor
  · intro h i
    obtain ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := (attained_iff i).mp hc
    have k := (clip_iff pos v b i (a i)).mp (h v hv i)
    have l := (abs_le.mp (h u hu i).1).2
    have e : clipped pos v b i = clipped pos (high lo hi T δ) b i := by
      simp only [clipped, ev]
    rw [e] at k
    rw [eu] at l
    exact ⟨k.1, by linarith only [l]⟩
  intro h x hx i
  have k := h i
  have upper := (clip_iff pos (high lo hi T δ) b i (a i)).mpr
    ⟨k.1, k.2.trans (add_le_add_right (width hc i) _)⟩
  obtain ⟨l,u⟩ := marginal hx i
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, upper.2⟩
  · linarith only [(abs_le.mp upper.1).1, u]
  · linarith only [k.2, l]

theorem reconstruct_iff (hc : Consistent lo hi T δ) (pos : ι → Prop) (b : ι → ℝ) :
    Recover pos lo hi T δ b ↔
    let L := clipped pos (high lo hi T δ) b
    let U := fun i => low lo hi T δ i + b i
    (∀ i, L i ≤ U i) ∧ (∑ i, L i) ≤ T ∧ T ≤ ∑ i, U i := by
  dsimp only
  constructor
  · rintro ⟨a, ha, hb⟩
    have h := (entries_iff hc pos b a).mp hb
    exact ⟨fun i => (h i).1.trans (h i).2,
      (sum_le_sum fun i _ => (h i).1).trans_eq ha,
      ha.ge.trans (sum_le_sum fun i _ => (h i).2)⟩
  rintro ⟨order, lower, upper⟩
  obtain ⟨a,ha,hb⟩ := fit_sum _ _ _ order lower upper
  exact ⟨a,ha,(entries_iff hc pos b a).mpr hb⟩

end Kasumi.General.Recovery.Slab
#print axioms Kasumi.General.Recovery.Slab.worst_bound
#print axioms Kasumi.General.Recovery.Slab.worst_attained
#print axioms Kasumi.General.Recovery.Slab.entries_iff
#print axioms Kasumi.General.Recovery.Slab.reconstruct_iff
