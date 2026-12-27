import PressureExactCG
import PressureExactRational

/-! Executable finite graph data. The semantics are exactly the saved-work objective on the two meshes, with no external reference solution. -/
namespace Kasumi.PressureExact
open Finset PressureWork

structure Data (V E : Type*) where
  src : E → V
  dst : E → V
  w : QVec E
  s₀ : QVec V
  s₁ : QVec V
  u : QVec E
  p : QVec V
  f : QVec E
  pos : ∀ e, 0 < w e
  nn₀ : ∀ i, 0 ≤ s₀ i
  nn₁ : ∀ i, 0 ≤ s₁ i

variable {V E : Type*} (a : Data V E)

noncomputable def first : Mesh V E :=
  ⟨a.src,a.dst,embed a.w,embed a.s₀,
    fun e => Rat.cast_pos.mpr (a.pos e),fun i => Rat.cast_nonneg.mpr (a.nn₀ i)⟩

noncomputable def last : Mesh V E :=
  ⟨a.src,a.dst,embed a.w,embed a.s₁,
    fun e => Rat.cast_pos.mpr (a.pos e),fun i => Rat.cast_nonneg.mpr (a.nn₁ i)⟩

theorem layouts : SameLayout (first a) (last a) := ⟨rfl,rfl⟩
theorem weights : (first a).w=(last a).w := rfl
theorem rational_data :
    RationalCase (first a) (last a) (embed a.u) (embed a.p) (embed a.f) :=
  ⟨⟨a.w,fun _ => rfl⟩,⟨a.s₀,fun _ => rfl⟩,⟨a.s₁,fun _ => rfl⟩,⟨a.u,fun _ => rfl⟩,
    ⟨a.p,fun _ => rfl⟩,⟨a.f,fun _ => rfl⟩⟩

def storage (t : ℚ) : QVec V := (1-t) • a.s₀+t • a.s₁

structure Matches (s : QVec V) (g : Mesh V E) : Prop where
  src : g.src=a.src
  dst : g.dst=a.dst
  w : g.w=embed a.w
  coeff : g.s=embed s

theorem left_data : Matches a a.s₀ (first a) := ⟨rfl,rfl,rfl,rfl⟩
theorem right_data : Matches a a.s₁ (last a) := ⟨rfl,rfl,rfl,rfl⟩

theorem path_data (t : ℚ) (ht : (t:ℝ) ∈ Domain) :
    Matches a (storage a t) (interpolate (first a) (last a) ht) := by
  refine ⟨rfl,rfl,fixed_weight _ _ ht (weights a),?_⟩
  rw [storage,embed_add,embed_smul,embed_smul,Rat.cast_sub,Rat.cast_one]
  rfl

variable [Fintype V] [Fintype E]

noncomputable def objective :=
  workAt (first a) (last a) (embed a.u) (embed a.p) (embed a.f)

theorem has_peak : ∃ x ∈ Domain, PeakAt (objective a) x :=
  peak_exists (exact_cuts _ _ (layouts a) (weights a) (embed a.u) (embed a.p) (embed a.f))
    (fun _ _ => zero_div _)

theorem has_rational_peak {x : ℝ} {q : ℚ} (hx : x ∈ Domain) (hp : PeakAt (objective a) x)
    (he : objective a x=q) : ∃ t : ℚ, (t:ℝ) ∈ Domain ∧ PeakAt (objective a) t := by
  obtain ⟨t,ht,hm,_⟩ :=
    rational_attainment _ _ (layouts a) (weights a) (rational_data a) hx hp he
  exact ⟨t,ht,hm⟩

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.layouts
#print axioms Kasumi.PressureExact.weights
#print axioms Kasumi.PressureExact.rational_data
#print axioms Kasumi.PressureExact.left_data
#print axioms Kasumi.PressureExact.right_data
#print axioms Kasumi.PressureExact.path_data
#print axioms Kasumi.PressureExact.has_peak
#print axioms Kasumi.PressureExact.has_rational_peak
