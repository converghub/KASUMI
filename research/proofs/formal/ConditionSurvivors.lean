import ConditionSingle
import ConditionBarriers

/-! Prune every algebraic barrier provably nonzero in the box. Each remaining polynomial has a unique local root once the box is sufficiently narrow. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {l u : ℝ} {p : Pol} {ps qs : List Pol} {B : ℕ → Box ℚ}
variable {t a b : ℚ} {J : Box ℚ} {C : ℕ → Box ℚ}

def keep (I : Box ℚ) (ps : List Pol) := ps.filter fun p => !clearOf p I
def uniqueAll (I : Box ℚ) (ps : List Pol) := ps.all fun p => isolate I p.length p

theorem survives (hx : x∈interval I) (hp : p∈ps) (he : E p x=0) : p∈keep I ps := by
  have hn : ¬clearOf p I=true := fun h => clear_sound h hx he
  exact List.mem_filter.mpr ⟨hp,by simp [hn]⟩

theorem keep_stable (hf : Focus B z) (ps : List Pol) :
    ∃ qs, Zeros qs z ∧ qs⊆ps ∧ ∀ᶠ k in atTop, keep (B k) ps=qs := by
  induction ps with
  | nil => exact ⟨[],by simp [Zeros],by simp,Eventually.of_forall fun _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨qs,hz,hs,hh⟩ := ih
    by_cases he : E p z=0
    · refine ⟨p::qs,List.forall_mem_cons.mpr ⟨he,hz⟩,List.cons_subset_cons p hs,?_⟩
      filter_upwards [hh] with k hk
      have hn : ¬clearOf p (B k)=true := fun h => clear_sound h (hf.covers k) he
      simpa [keep,hn] using congrArg (p::·) hk
    refine ⟨qs,hz,hs.trans (List.subset_cons_of_subset p (List.Subset.refl _)),?_⟩
    filter_upwards [hh,clear_stable hf he] with k hk hc
    simpa [keep,hc] using hk

theorem unique_stable (hf : Focus B z) (hc : Clean ps) (hz : Zeros ps z) :
    ∀ᶠ k in atTop, uniqueAll (B k) ps=true := by
  induction ps with
  | nil => simp [uniqueAll]
  | cons p ps ih =>
    obtain ⟨hh,he⟩ := List.forall_mem_cons.mp hc
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp hz
    filter_upwards [ih he hb,isolate_stable hf p.length le_rfl hh ha] with k hk hu
    simpa [uniqueAll,hu] using hk

theorem unique_at (hx : x∈interval I) (hh : Hit ps x) (hu : uniqueAll I (keep I ps)=true)
    (hy : y∈interval I) (he : Zeros (keep I ps) y) : x=y := by
  obtain ⟨p,hp,hr⟩ := hh
  have hs := survives hx hp hr
  exact isolate_sound (List.all_eq_true.mp hu _ hs) x hx y hy hr (he _ hs)

end Kasumi.Condition
#print axioms Kasumi.Condition.survives
#print axioms Kasumi.Condition.keep_stable
#print axioms Kasumi.Condition.unique_stable
#print axioms Kasumi.Condition.unique_at
