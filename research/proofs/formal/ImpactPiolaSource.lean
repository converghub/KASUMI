import ImpactPiolaEnds

/-! A test supported in the open box may still sample the material
surface. With the normal pointing into the solid, the distributional
source there is the normal column for the constraint and its negative
times the plate velocity for the evolution. No wave contribution remains. -/
noncomputable section
namespace Kasumi.Impact.Piola
open Coupled Wedge Film MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) {ψ : Scalar}

def EndsOff (ψ : Scalar) := ∀ z : X,
  z 0 = w.start ∨ z 0 = w.finish ∨ z 1 = w.right → ψ z = 0

def OffWall (S : Stack) (ψ : Scalar) :=
  ∀ z : X, z 1 = Solution.wall S (z 0) → ψ z = 0

theorem supported_ends (hs : w.Supported ψ) : EndsOff w ψ ∧ Vanishes ψ := by
  constructor
  · intro z hz
    apply hs z
    rintro ⟨a,e,_,r,_⟩
    rcases hz with k|k|k
    · exact a.ne k.symm
    · exact e.ne k
    exact r.ne k
  intro z hz
  apply hs z
  rintro ⟨_,_,_,_,a,c,e,f⟩
  rcases hz with k|k|k|k
  · exact a.ne k.symm
  · exact c.ne k
  · exact e.ne k.symm
  exact f.ne k

theorem traces_off (hs : EndsOff w ψ) (C E : Current) :
    traces w C E ψ = -leftEnd w C E ψ + transverse w C E ψ := by
  have ha (z : X) (h : z 0 = w.start) := hs z (.inl h)
  have he (z : X) (h : z 0 = w.finish) := hs z (.inr (.inl h))
  have hr (z : X) (h : z 1 = w.right) := hs z (.inr (.inr h))
  simp only [traces,terminal,initial,rightEnd,Second.slice_off ha,Second.slice_off he,
    end_face _ _ _ _ hr,sub_zero,add_zero,zero_sub,zero_add]

theorem sides_off (hs : Vanishes ψ) (C E : Current) : transverse w C E ψ = 0 := by
  simp only [transverse,walls_zero hs,add_zero]

theorem wall_trace_zero (hs : OffWall S ψ) (f g : Scalar) :
    span w.start S.arrive (still S.depth) (fun z => ψ z * f z) +
      span S.arrive w.finish (aligned S) (fun z => ψ z * g z) = 0 := by
  have h₀ : span w.start S.arrive (still S.depth) (fun z => ψ z * f z) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro p hp
    have ht := ((footprint_iff _).mp hp).1.2
    apply mul_eq_zero_of_left _ _
    apply hs
    change pos (still S.depth) (p 0) = Solution.wall S (p 0)
    rw [still_pos,Solution.wall,max_eq_right (sub_nonpos.mpr ht),mul_zero,add_zero]
  rw [h₀,zero_add]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro p hp
  have ht := ((footprint_iff _).mp hp).1.1
  apply mul_eq_zero_of_left _ _
  apply hs
  change pos (aligned S) (p 0) = Solution.wall S (p 0)
  rw [aligned,path_pos,Solution.wall,max_eq_left (sub_nonneg.mpr ht)]

theorem wall_off (hs : OffWall S ψ) :
    wallTest w ψ = 0 ∧ ∀ j, wallMotion d w b j ψ = 0 := by
  refine ⟨?_,fun j => wall_trace_zero w hs (fun z => axial 0 (d.rate * y b z) j)
    (fun z => axial S.speed (d.rate * y b z) j)⟩
  simpa only [mul_one,wallTest] using wall_trace_zero w hs (fun _ => 1) (fun _ => 1)

theorem solid_test (hs : ∀ z, S.material z ≠ .solid → ψ z = 0) : OffWall S ψ := by
  intro z hz
  apply hs
  intro hm
  exact ((Solution.right_solid z S).mp hm).ne hz.symm

variable (h : S.Oriented) (hp : ContDiff ℝ 1 ψ)
include h hp

theorem constraint_source (hs : w.Supported ψ) (A : Axis) :
    Weak w ψ (solidColumn d w b i A) (-(wallTest w ψ * charge S A)) := by
  obtain ⟨he,hy⟩ := supported_ends w hs
  have k := field_column d w b i h hp A
  rw [traces_off w he,sides_off w hy,(column_ends d w b h A ψ).2,add_zero] at k
  exact k

theorem evolution_source (hs : w.Supported ψ) (j A : Axis) :
    Weak w ψ (solidEvolution d w b i j A) (wallMotion d w b j ψ * charge S A) := by
  obtain ⟨he,hy⟩ := supported_ends w hs
  have k := field_evolution d w b i h hp j A
  rw [traces_off w he,sides_off w hy,(evolution_ends d w b h j A ψ).2,add_zero,
    mul_neg,neg_neg] at k
  exact k

theorem distribution (hs : w.Supported ψ) (A : Axis) :
    -(∫ z in w.box, ∑ k, solidColumn d w b i A k z * dx k ψ z) =
      wallTest w ψ * charge S A ∧
    ∀ j, -(∫ z in w.box, ∑ k, solidEvolution d w b i j A k z * dx k ψ z) =
      -(wallMotion d w b j ψ * charge S A) := by
  rw [(constraint_source d w b i h hp hs A).identity,neg_neg]
  exact ⟨rfl,fun j => congrArg Neg.neg (evolution_source d w b i h hp hs j A).identity⟩

theorem intrinsic (hs : w.Supported ψ) (hw : OffWall S ψ) (A : Axis) :
    Weak w ψ (solidColumn d w b i A) 0 ∧ ∀ j, Weak w ψ (solidEvolution d w b i j A) 0 := by
  obtain ⟨hc,hv⟩ := wall_off d w b hw
  constructor
  · simpa only [hc,zero_mul,neg_zero] using constraint_source d w b i h hp hs A
  intro j
  simpa only [hv,zero_mul] using evolution_source d w b i h hp hs j A

theorem transverse_columns (hs : w.Supported ψ) (A : Axis) (ha : A ≠ 0) :
    Weak w ψ (solidColumn d w b i A) 0 ∧ ∀ j, Weak w ψ (solidEvolution d w b i j A) 0 := by
  have hc : charge S A = 0 := by fin_cases A <;> first | contradiction | simp [charge,axis]
  constructor
  · simpa only [hc,mul_zero,neg_zero] using constraint_source d w b i h hp hs A
  intro j
  simpa only [hc,mul_zero] using evolution_source d w b i h hp hs j A

end Kasumi.Impact.Piola
#print axioms Kasumi.Impact.Piola.supported_ends
#print axioms Kasumi.Impact.Piola.traces_off
#print axioms Kasumi.Impact.Piola.sides_off
#print axioms Kasumi.Impact.Piola.wall_trace_zero
#print axioms Kasumi.Impact.Piola.wall_off
#print axioms Kasumi.Impact.Piola.solid_test
#print axioms Kasumi.Impact.Piola.constraint_source
#print axioms Kasumi.Impact.Piola.evolution_source
#print axioms Kasumi.Impact.Piola.distribution
#print axioms Kasumi.Impact.Piola.intrinsic
#print axioms Kasumi.Impact.Piola.transverse_columns
