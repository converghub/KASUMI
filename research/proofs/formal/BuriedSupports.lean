import BuriedInvariant

noncomputable section
namespace Kasumi.Buried.Extremal
open Polynomial Finset Set
open scoped Polynomial

variable {a : Range} {N : ℕ} {S T : Train a}

def cover (a : Range) (U : Finset ℝ) :=
  (insert a.lo (insert a.hi (U.filter (· ∈ Ioo a.lo a.hi)))).image loc

theorem small_cover {U : Finset ℝ} (hu : U.card ≤ N-1) (hn : 0 < N) :
    (cover a U).card ≤ N+1 := by
  unfold cover
  apply le_trans card_image_le
  apply le_trans (card_insert_le _ _)
  have hv := card_insert_le a.hi (U.filter (· ∈ Ioo a.lo a.hi))
  have hw : (U.filter (· ∈ Ioo a.lo a.hi)).card ≤ U.card := card_filter_le _ _
  omega

theorem tight_of_small (ha : a.lo < a.hi) (hn : 0 < N)
    (hs : S.points.length=N) (ht : T.points.length=N)
    (hm : Matches (N-1) S T) (hg : inverse T < inverse S)
    (U : Finset ℝ) (hu : U.card ≤ N-1)
    (he : ∀ p ∈ S.points ++ T.points, p ∈ Ioo a.lo a.hi → p ∈ U) :
    Tight N (loc a.hi) (loc a.lo) S.points T.points (cover a U) := by
  have hall (p : ℝ) (hp : p ∈ S.points ++ T.points) : loc p ∈ cover a U := by
    have hx : Admits a p := (List.mem_append.mp hp).elim (S.valid p) (T.valid p)
    apply Finset.mem_image_of_mem
    simp only [Finset.mem_insert,mem_filter]
    rcases hx.1.eq_or_lt with rfl'|h₁
    · exact .inl rfl'.symm
    rcases hx.2.eq_or_lt with rfl'|h₂
    · exact .inr (.inl rfl')
    exact .inr (.inr ⟨he p hp ⟨h₁,h₂⟩,h₁,h₂⟩)
  refine ⟨hn,hs,ht,apart hs ht hm hg,
    fun p hp => hall p (List.mem_append_left _ hp),
    fun p hp => hall p (List.mem_append_right _ hp),
    Finset.mem_image_of_mem _ (by simp),Finset.mem_image_of_mem _ (by simp),?_,?_,small_cover hu hn⟩
  · unfold loc
    linarith
  intro v hv
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
  simp only [Finset.mem_insert,mem_filter] at hp
  unfold loc
  rcases hp with rfl|rfl|⟨_,h₁,h₂⟩ <;> constructor <;> linarith

end Kasumi.Buried.Extremal
#print axioms Kasumi.Buried.Extremal.small_cover
#print axioms Kasumi.Buried.Extremal.tight_of_small
