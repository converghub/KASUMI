import BoxTransfer

/-! The three extreme intervals at unit load coefficient require only four vectors. Interior extrema need no separate tests. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α : Type} {D : Set α} {u f g : α → ℝ} {d h q r x y z t a b c w : ℝ}
variable {e : Span ℝ} {C : Limits ℝ} (P : Profile D u f q C)

variable {P Q : List (Span ℝ)} {I J : Span ℝ} {X Y Z : List ℝ} {m n i j : ℕ}

variable {F G : ℝ → ℝ} {s : ℝ}

variable (H : Range P a b)

variable (hf : ConvexResponse F G) (hc : ContinuousOn F (Ioi 1)) (hl : Gentle F)


def segments (P : List (Span K)) (a b : K) (F : K → K) (w : Span K) : Limits K :=
  ⟨⟨a,b⟩,⟨total F (flat P a),total F (pack P b)⟩,w⟩
def complementRange (P : List (Span K)) (a b : K) (F : K → K) : Span K :=
  ⟨a-total F (pack P a),b-total F (flat P b)⟩
def balanced (P : List (Span K)) (a b : K) (F : K → K) :=
  segments P a b F (complementRange P a b F)

include H
theorem lower_endpoint : a∈Icc a b := ⟨le_rfl,H.nonempty⟩
theorem upper_endpoint : b∈Icc a b := ⟨H.nonempty,le_rfl⟩
theorem load_extremes : Exact (Domain P a b) List.sum ⟨a,b⟩ := by
  have ha := (both H (lower_endpoint H)).1
  have hb := (both H (upper_endpoint H)).2
  exact ⟨⟨_,ha.1,ha.2⟩,⟨_,hb.1,hb.2⟩,fun _ h => h.2⟩

include hf hc hl
theorem maximum_heat :
    Exact (Domain P a b) (total F) ⟨total F (flat P a), total F (pack P b)⟩ := by
  refine ⟨⟨_,(both H (lower_endpoint H)).1.1,rfl⟩,⟨_,(both H (upper_endpoint H)).2.1,rfl⟩,?_⟩
  intro X hx
  have he := (values H hf hc hx.2).1.encloses X ⟨hx,rfl⟩
  exact ⟨(bands H hl (lower_endpoint H) hx.2 hx.2.1).1.trans he.1,
    he.2.trans (bands H hl hx.2 (upper_endpoint H) hx.2.2).2.2.1⟩

theorem maximum_work :
    Exact (Domain P a b) (fun X => 1*X.sum-total F X) (complementRange P a b F) := by
  have ha := (both H (lower_endpoint H)).2
  have hb := (both H (upper_endpoint H)).1
  refine ⟨⟨_,ha.1,by rw [one_mul,ha.2];rfl⟩,⟨_,hb.1,by rw [one_mul,hb.2];rfl⟩,?_⟩
  intro X hx
  have he := (values H hf hc hx.2).1.encloses X ⟨hx,rfl⟩
  have hs := (bands H hl (lower_endpoint H) hx.2 hx.2.1).2.2.2
  have ht := (bands H hl hx.2 (upper_endpoint H) hx.2.2).2.1
  change a-(sectionValues F P a).hi≤1*X.sum-total F X ∧
    1*X.sum-total F X≤b-(sectionValues F P b).lo
  exact ⟨by linarith only [hs,he.2],by linarith only [ht,he.1]⟩

theorem region : Profile (Domain P a b) List.sum (total F) 1 (balanced P a b F) :=
  ⟨one_pos,le_rfl,load_extremes H,maximum_heat H hf hc hl,maximum_work H hf hc hl⟩

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.lower_endpoint
#print axioms Kasumi.PressureBox.upper_endpoint
#print axioms Kasumi.PressureBox.load_extremes
#print axioms Kasumi.PressureBox.maximum_heat
#print axioms Kasumi.PressureBox.maximum_work
#print axioms Kasumi.PressureBox.region
