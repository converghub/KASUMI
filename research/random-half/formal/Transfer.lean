import Base
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
The fixed-support lower witness for divergence observations.
No integrality or connectivity hypothesis is needed. Instead of constructing
a path with distinct vertices, we compose two feasible local transfers by
averaging them. This suffices to saturate the boundary of a reachable set.
-/

noncomputable section
namespace Kasumi
namespace Residual

variable {V E : Type} [DecidableEq V] [Fintype E]

theorem continuous_div (G : Net V E) (v : V) :
    Continuous (fun f => div G f v) := by
  unfold div
  refine continuous_finset_sum _ ?_
  intro e _
  apply Continuous.sub
  · by_cases h : G.src e = v
    · simpa only [if_pos h] using (continuous_apply e : Continuous (fun g : E → ℝ => g e))
    · simp only [if_neg h]; exact continuous_const
  · by_cases h : G.dst e = v
    · simpa only [if_pos h] using (continuous_apply e : Continuous (fun g : E → ℝ => g e))
    · simp only [if_neg h]; exact continuous_const

/-- A positive transfer, arbitrarily small, leaving all other cells unchanged. -/
def Push (G : Net V E) (f : E → ℝ) (x y : V) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, 0 < t → t ≤ d → ∃ g, Fits G g ∧
    ∀ v, div G g v = div G f v + ((if x = v then t else 0) - (if y = v then t else 0))

variable {G : Net V E} {f : E → ℝ} {x y z : V}

theorem stay (hf : Fits G f) (x : V) : Push G f x x :=
  ⟨1, one_pos, fun _ _ _ => ⟨f,hf,fun _ => by simp⟩⟩

theorem chain (hxy : Push G f x y) (hyz : Push G f y z) : Push G f x z := by
  obtain ⟨a,ha,pa⟩ := hxy
  obtain ⟨b,hb,pb⟩ := hyz
  refine ⟨min a b / 2, half_pos (lt_min ha hb), ?_⟩
  intro t ht h
  have ha' := h.trans (div_le_div_of_nonneg_right (min_le_left _ _) (show (0:ℝ) ≤ 2 by norm_num))
  have hb' := h.trans (div_le_div_of_nonneg_right (min_le_right _ _) (show (0:ℝ) ≤ 2 by norm_num))
  obtain ⟨p,hp,hp'⟩ := pa (2*t) (by linarith only [ht]) (by linarith only [ha'])
  obtain ⟨q,hq,hq'⟩ := pb (2*t) (by linarith only [ht]) (by linarith only [hb'])
  let g := fun e => (p e + q e) / 2
  refine ⟨g, ?_, ?_⟩
  · intro e
    dsimp [g]
    obtain ⟨h1,h2⟩ := abs_le.mp (hp e)
    obtain ⟨h3,h4⟩ := abs_le.mp (hq e)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro v
    have had : 2 * div G g v = div G p v + div G q v := by
      unfold div
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      dsimp [g]
      split_ifs <;> ring
    rw [hp',hq'] at had
    split_ifs at * <;> linarith only [had]

theorem bump (hf : Fits G f) (e : E) (q : ℝ) (hq : |f e + q| ≤ G.cap e) :
    ∃ g, Fits G g ∧ ∀ v, div G g v = div G f v +
      ((if G.src e = v then q else 0) - (if G.dst e = v then q else 0)) := by
  classical
  let g := fun a => f a + if e = a then q else 0
  refine ⟨g, ?_, ?_⟩
  · intro a
    by_cases h : e = a
    · subst a; simpa [g] using hq
    · simpa [g,h] using hf a
  · intro v
    let u := (if G.src e = v then q else 0) - (if G.dst e = v then q else 0)
    have hu : u = ∑ a : E, if e = a then u else 0 := by simp
    change _ = _ + u
    conv_rhs => rhs; rw [hu]
    unfold div
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : e = a
    · subst a
      simp only [g, u, if_true]
      split_ifs <;> ring
    · simp [h,g]

theorem forward (hf : Fits G f) (e : E) (h : f e < G.cap e) :
    Push G f (G.src e) (G.dst e) := by
  refine ⟨G.cap e - f e, sub_pos.mpr h, ?_⟩
  intro t ht ht'
  apply bump hf
  have h1 := (abs_le.mp (hf e)).1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem backward (hf : Fits G f) (e : E) (h : -G.cap e < f e) :
    Push G f (G.dst e) (G.src e) := by
  refine ⟨f e - -G.cap e, sub_pos.mpr h, ?_⟩
  intro t ht ht'
  have h1 := (abs_le.mp (hf e)).2
  have hq : |f e + -t| ≤ G.cap e := abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨g,hg,hv⟩ := bump hf e (-t) hq
  refine ⟨g,hg,fun v => ?_⟩
  rw [hv]
  split_ifs <;> ring

end Residual
end Kasumi
