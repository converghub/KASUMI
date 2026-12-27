import ConditionPivots

/-! Both sharp endpoints vanish on nontrivial polynomials found without enumerating principal minors. -/
namespace Kasumi.Condition
open Cut Fiber Filter Topology

variable {n : ℕ} {L : System n} {S : List Band} {x y z : ℝ} {I : Box ℚ} {k : ℕ}
variable {l u : ℝ} {p : Pol} {ps qs : List Pol} {B : ℕ → Box ℚ}

def Hit (ps : List Pol) (x : ℝ) := ∃ p∈ps, E p x=0
def Clean (ps : List Pol) := ∀ p∈ps, leading p

def marks (L : System n) (S : List Band) (I : Box ℚ) :=
  [1,-I.1] :: [-1,I.2] :: (walls S ++ pencil L)
def barriers (L : System n) (S : List Band) (I : Box ℚ) :=
  ((marks L S I).map trim).filter fun p => !p.isEmpty

theorem pos_interior (hh : Pos ps x) (hf : Free ps x) : ∀ᶠ y in 𝓝 x, Pos ps y := by
  induction ps with
  | nil => simp [Pos]
  | cons p ps ih =>
    rw [pos_cons] at hh
    rw [free_cons] at hf
    rcases hh.1.eq_or_lt with h|h
    · filter_upwards [ih hh.2 hf.2] with y hy
      exact pos_cons.mpr ⟨(zero_trim (hf.1 h.symm) y).ge,hy⟩
    filter_upwards [ih hh.2 hf.2,stays_pos h] with y hy hv
    exact pos_cons.mpr ⟨hv.le,hy⟩

theorem barrier_clean (L : System n) (S : List Band) (I : Box ℚ) : Clean (barriers L S I) := by
  intro p hp
  obtain ⟨hm,hh⟩ := List.mem_filter.mp hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hm
  cases h : trim q with
  | nil => simp [h] at hh
  | cons a p => exact head_ne h

theorem barrier_free (hn : ¬Hit (barriers L S I) x) : Free (marks L S I) x := by
  intro p hp he
  by_contra h
  have hu : trim p∈barriers L S I := List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨p,hp,rfl⟩,by simp [h]⟩
  exact hn ⟨trim p,hu,(trimmed p x).trans he⟩

theorem interior_of_miss (hh : Legal L S I x) (hn : ¬Hit (barriers L S I) x) :
    ∀ᶠ y in 𝓝 x, Legal L S I y := by
  have hf := barrier_free hn
  rw [marks,free_cons,free_cons,free_append] at hf
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hf
  have ha : (I.1:ℝ)<x := by
    refine lt_of_le_of_ne hh.1.1 fun he => ?_
    have ht := h₁ (by simp [E,he])
    simp [trim] at ht
  have hb : x<(I.2:ℝ) := by
    refine lt_of_le_of_ne hh.1.2 fun he => ?_
    have ht := h₂ (by simp [E,he])
    simp [trim] at ht
  filter_upwards [lt_mem_nhds ha,gt_mem_nhds hb,
    pos_interior ((wall_iff ..).mpr hh.2.2) h₃,pencil_interior hh.2.1 h₄] with y hy hz hw hp
  exact ⟨⟨le_of_lt hy,le_of_lt hz⟩,hp,(wall_iff ..).mp hw⟩

theorem endpoints (he : Ends L S I l u) :
    Hit (barriers L S I) l ∧ Hit (barriers L S I) u := by
  constructor
  · by_contra hn
    have ht : {x | Legal L S I x} ∈ 𝓝 l := interior_of_miss (least he) hn
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp ht
    have hx : l-r/2 ∈ Metric.ball l r := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith
    linarith only [((he.exact _).mp (h hx)).1,hr]
  by_contra hn
  have ht : {x | Legal L S I x} ∈ 𝓝 u := interior_of_miss (greatest he) hn
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp ht
  have hx : u+r/2 ∈ Metric.ball u r := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  linarith only [((he.exact _).mp (h hx)).2,hr]

end Kasumi.Condition
#print axioms Kasumi.Condition.pos_interior
#print axioms Kasumi.Condition.barrier_clean
#print axioms Kasumi.Condition.barrier_free
#print axioms Kasumi.Condition.interior_of_miss
#print axioms Kasumi.Condition.endpoints
