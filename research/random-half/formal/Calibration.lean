import Objective

/-! Finite-valued dual labels from a single maximizing face field.
They are monotone under every feasible infinitesimal transfer. -/
noncomputable section
namespace Kasumi
open Residual
open OrderLaw.Oracle (value)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

private theorem best_weighted (G : Net V E) (w : V → ℝ) (S : Finset V) (err : V → ℝ) (he : ∀ v, 0 ≤ err v) :
    ∃ f, Fits G f ∧ (∀ v ∈ S, |div G f v| ≤ err v) ∧
      ∀ g, Fits G g → (∀ v ∈ S, |div G g v| ≤ err v) →
        value w (div G g) ≤ value w (div G f) := by
  let X := Set.Icc (-G.cap) G.cap ∩ ⋂ v ∈ S, {f | |div G f v| ≤ err v}
  have hc : IsCompact X := isCompact_Icc.inter_right
    (isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_le (continuous_div G v).abs continuous_const)
  have hm (f : E → ℝ) : f ∈ X ↔ Fits G f ∧ (∀ v ∈ S, |div G f v| ≤ err v) := by
    simp only [X, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, Set.mem_Icc, Fits,
      abs_le, Pi.le_def, Pi.neg_apply, forall_and]
  have hn : X.Nonempty := by
    refine ⟨0, (hm _).mpr ⟨fun e => ?_, fun v _ => ?_⟩⟩
    · simpa using G.nonneg e
    · simpa [div] using he v
  have hcon : Continuous (fun f => value w (div G f)) :=
    continuous_finset_sum _ (fun v _ => continuous_const.mul (continuous_div G v))
  obtain ⟨f,hf,hmax⟩ := hc.exists_isMaxOn hn hcon.continuousOn
  exact ⟨f, ((hm f).mp hf).1, ((hm f).mp hf).2, fun g hg hu =>
    hmax ((hm g).mpr ⟨hg,hu⟩)⟩

private theorem compare_reachable {G : Net V E} {f : E → ℝ} {x y : V}
    {w err : V → ℝ} {S : Finset V}
     (hS : ∀ v ∈ S, |div G f v| ≤ err v)
    (hmax : ∀ g, Fits G g → (∀ v ∈ S, |div G g v| ≤ err v) →
        value w (div G g) ≤ value w (div G f))
    (hu : x ∈ S → div G f x < err x)
    (hv : y ∈ S → -err y < div G f y) (hxy : Push G f x y) : w x ≤ w y := by
  by_contra! hlt
  obtain ⟨d,hd,ht⟩ := hxy
  let a := if x ∈ S then err x - div G f x else d
  let b := if y ∈ S then div G f y - -err y else d
  have ha : 0 < a := by
    unfold a
    split
    · exact sub_pos.mpr (hu ‹_›)
    · exact hd
  have hb : 0 < b := by
    unfold b
    split
    · exact sub_pos.mpr (hv ‹_›)
    · exact hd
  let t := min d (min a b)
  have hp : 0 < t := lt_min hd (lt_min ha hb)
  obtain ⟨g,hg,hg'⟩ := ht t hp (min_le_left _ _)
  have hgS : ∀ v ∈ S, |div G g v| ≤ err v := by
    intro v hvs
    obtain ⟨lo,hi⟩ := abs_le.mp (hS v hvs)
    rw [hg']
    have hn : x ≠ y := fun ex => (ne_of_gt hlt) (congrArg w ex)
    by_cases ex : x = v
    · subst v
      have hta : t ≤ a := (min_le_right _ _).trans (min_le_left _ _)
      rw [show a = err x - div G f x by simp [a,hvs]] at hta
      rw [if_pos rfl, if_neg hn.symm]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [if_neg ex]
    by_cases ey : y = v
    · subst v
      have htb : t ≤ b := (min_le_right _ _).trans (min_le_right _ _)
      rw [show b = div G f y - -err y by simp [b,hvs]] at htb
      rw [if_pos rfl]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simpa only [if_neg ey, sub_zero, add_zero] using hS v hvs
  have h := hmax g hg hgS
  unfold value at h
  simp only [hg', mul_add, mul_sub, mul_ite, mul_zero, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Fintype.sum_ite_eq] at h
  linarith only [h,mul_lt_mul_of_pos_right hlt hp]

/-- The residual reachability construction works for every finite
real-valued goal w, including ties and unobserved components. -/
theorem calibration (G : Net V E) (w : V → ℝ) (S : Finset V) (err : V → ℝ)
    (he : ∀ i, 0 ≤ err i) :
    ∃ (u : V → ℝ) (f : E → ℝ), (∀ i, u i ∈ labels w) ∧ edit w u ⊆ S ∧
      Fits G f ∧ (∀ i ∈ S, |div G f i| ≤ err i) ∧ Tight G w u err f := by
  classical
  obtain ⟨f,hf,hS,hmax⟩ := best_weighted G w S err he
  let canRaise := fun x => x ∈ S → div G f x < err x
  let canLower := fun x => x ∈ S → -err x < div G f x
  -- Including all global minimizers gives a fallback when no
  -- unsaturated source reaches the current vertex.
  let C := fun i => Finset.univ.filter (fun x =>
    (∀ j, w x ≤ w j) ∨ (canRaise x ∧ Push G f x i))
  have mem (i x) : x ∈ C i ↔ (∀ j, w x ≤ w j) ∨ (canRaise x ∧ Push G f x i) := by
    simp only [C,Finset.mem_filter,Finset.mem_univ,true_and]
  have nonempty (i : V) : (C i).Nonempty := by
    obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ w ⟨i,Finset.mem_univ i⟩
    exact ⟨a,(mem i a).mpr (Or.inl (fun j => ha j (Finset.mem_univ j)))⟩
  choose z hz largest using fun i => Finset.exists_max_image (C i) w (nonempty i)
  let u := fun i => w (z i)
  have mono {i j} (h : Push G f i j) : u i ≤ u j := by
    apply largest j
    apply (mem j _).mpr
    rcases (mem i _).mp (hz i) with hmin|⟨hx,hy⟩
    · exact Or.inl hmin
    · exact Or.inr ⟨hx,chain hy h⟩
  have above (i : V) (h : canRaise i) : w i ≤ u i :=
    largest i i ((mem i i).mpr (Or.inr ⟨h,stay hf i⟩))
  have below (i : V) (h : canLower i) : u i ≤ w i := by
    rcases (mem i _).mp (hz i) with hmin|⟨hx,hy⟩
    · exact hmin i
    · exact compare_reachable hS hmax hx h hy
  have support : edit w u ⊆ S := by
    intro i hi
    by_contra hn
    exact (Finset.mem_filter.mp hi).2 (le_antisymm
      (above i (fun hs => (hn hs).elim)) (below i (fun hs => (hn hs).elim)))
  refine ⟨u,f,fun i => Finset.mem_image.mpr ⟨z i,Finset.mem_univ _,rfl⟩,support,hf,hS,
    ?_,?_,?_,?_⟩
  · intro e h
    exact le_antisymm (abs_le.mp (hf e)).2
      (le_of_not_gt fun h' => (not_le.mpr h) (mono (forward hf e h')))
  · intro e h
    exact le_antisymm (le_of_not_gt fun h' => (not_le.mpr h) (mono (backward hf e h')))
      (abs_le.mp (hf e)).1
  · intro i h
    have hi := support (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h.ne'⟩)
    exact le_antisymm (abs_le.mp (hS i hi)).2
      (le_of_not_gt fun ht => (not_le.mpr h) (above i (fun _ => ht)))
  · intro i h
    have hi := support (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h.ne⟩)
    exact le_antisymm (le_of_not_gt fun ht => (not_le.mpr h) (below i (fun _ => ht)))
      (abs_le.mp (hS i hi)).1

end Kasumi
#print axioms Kasumi.calibration
