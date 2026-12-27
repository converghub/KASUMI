import WindowCount

/-! The Hall condition expressed using endpoints in the supplied list. -/
namespace Kasumi.Window
open Finset RawRank
variable {U V : List ℝ} {B : List Span} {l u : ℚ}

def Sound (B : List Span) := ∀ r∈B, r.1≤r.2

def Lots (B : List Span) (U : List ℝ) :=
  ∀ r∈B, ∀ q∈B, r.1≤q.2 → contained B r.1 q.2 ≤ fills U r.1 q.2

theorem by_label (B : List Span) (U : List ℝ) :
    Lots B U ↔ Enough (fun i => (B.get i).1) (fun i => (B.get i).2) U.get := by
  simp only [Lots,Enough,contained_eq,fills_eq]
  constructor
  · intro h i j
    exact h _ (List.get_mem _ i) _ (List.get_mem _ j)
  intro h r hr s hs
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hs
  exact h i j

theorem by_injection (h : Sound B) (U : List ℝ) :
    Lots B U ↔ ∃ f : Fin B.length → Fin U.length, Function.Injective f ∧
      ∀ i, Inside (U.get (f i)) (B.get i) :=
  (by_label ..).trans (interval_hall (fun i => h _ (List.get_mem _ i)))

theorem by_places (h : Sound B) (hp : Places U B) : Lots B U := by
  obtain ⟨he,hv⟩ := List.forall₂_iff_get.mp hp
  apply (by_injection h U).mpr
  refine ⟨Fin.cast he.symm, ?_,fun i => hv i.val (by omega) i.isLt⟩
  intro i j hh
  exact Fin.ext (congrArg (@Fin.val U.length) hh)

theorem enough_places (h : Sound B) (hp : Compatible U B) : Lots B U := by
  obtain ⟨V,he,hv⟩ := hp
  intro r hr q hq hlo
  rw [←fills_perm he]
  exact by_places h hv _ hr _ hq hlo

theorem labeled_perm {m n : ℕ} (he : m=n) (f : Fin m → Fin n)
    (hf : Function.Injective f) (g : Fin n → ℝ) :
    (List.ofFn (g ∘ f)).Perm (List.ofFn g) := by
  subst n
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩
  exact Equiv.Perm.ofFn_comp_perm (Equiv.ofBijective f hb) g

theorem matching (h : Sound B) (he : U.length=B.length) :
    Compatible U B ↔ Lots B U := by
  refine ⟨enough_places h,fun hh => ?_⟩
  obtain ⟨f,hf,hp⟩ := (by_injection h U).mp hh
  refine ⟨List.ofFn (U.get ∘ f),?_,List.forall₂_iff_get.mpr ⟨by simp,?_⟩⟩
  · simpa only [List.ofFn_get] using labeled_perm he.symm f hf U.get
  intro i hi hj
  rw [List.get_ofFn]
  exact hp ⟨i,hj⟩

theorem quota (h : Sound B) (he : U.length=B.length) :
    Compatible U B ↔ ∀ r∈B, ∀ q∈B, r.1≤q.2 →
      contained B r.1 q.2 + beyond U r.1 q.2 ≤ B.length := by
  rw [matching h he,Lots]
  refine forall_congr' fun r => forall_congr' fun _ => forall_congr' fun q =>
    forall_congr' fun _ => forall_congr' fun hrq => ?_
  have hm := fills_complement hrq U
  omega

end Kasumi.Window
#print axioms Kasumi.Window.by_label
#print axioms Kasumi.Window.by_injection
#print axioms Kasumi.Window.by_places
#print axioms Kasumi.Window.enough_places
#print axioms Kasumi.Window.labeled_perm
#print axioms Kasumi.Window.matching
#print axioms Kasumi.Window.quota
