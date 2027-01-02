import medium_gc_exterior_triangular
import medium_gc_kernel_dense
import medium_gc_separation
import medium_gc_floor
import medium_certificate
import medium_mach

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Global
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open scoped RealInnerProductSpace NNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem exterior_protected {L : Kernel H} {b : Body} (h : Exterior L b) :
    Protected L b := by
  intro p hp
  by_cases hi : p ∈ interior b.region
  · exact .inl (thick_interior hi)
  · exact .inr fun q => exterior_boundary h q hi

variable [CompleteSpace H] {S : System H} {q v : H} {T r : ℝ}

/-- No assumption about global injectivity is needed for continuation.
With global inversion on admissible states all material interfaces move under
one diffeomorphism. -/
theorem global_guard (safe : Protected S.L S.b) (hr : 0 < r) (hq : q ∈ Good S.L S.b.region)
    (v : H) : ∃ x, ∀ t : ℝ, 0 ≤ t →
      Motion (bulk S) r q v t x ∧
      (∀ y, Motion (bulk S) r q v t y → EqOn x y (Icc 0 t)) ∧
      Sweep.Balanced (total (bulk S) r (start q v)) (total (bulk S) r (x t))
        (account (x t).2.2 0) ∧ Sweep.Nonnegative (account (x t).2.2 0) ∧
      (InvertibleOnGood S.L S.b → Function.Bijective (place S.L (x t).1) ∧
       ∀ A D : Set Vec,
        frontier (place S.L (x t).1 '' A) ∩ frontier (place S.L (x t).1 '' D) =
          place S.L (x t).1 '' (frontier A ∩ frontier D)) := by
  obtain ⟨x,hx⟩ := guarded_path (S:=S) safe hr hq v
  refine ⟨x,fun t ht => ?_⟩
  have hu := hx t ht
  have hi := right_mem_Icc.mpr ht
  have hg := (hu.2 t hi).1
  have he := energy_book hu hi
  exact ⟨hu,fun _ hy => motion_unique hu hy,he.1,he.2,
    fun h => ⟨(h _ hg).1,good_interface h hg⟩⟩

theorem separated_bounded (hq : q ∈ Good S.L S.b.region) (hs : Separated S q v T) :
    BoundedFamily S q v T := by
  obtain ⟨δ,hδ,hf⟩ := hs
  obtain ⟨M,hm⟩ := floor_bound S q v hq T hδ
  refine ⟨M,fun ρ hρ => ?_⟩
  obtain ⟨r,⟨hr,hr'⟩,x,hx,hl⟩ := hf (min ρ 1) (lt_min hρ one_pos)
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr'
  exact ⟨r,⟨hr,hr₁⟩,x,hx,fun t ht => hm _ ⟨hr,hr₂⟩ _ hx t ht (hl t ht)⟩

theorem uniform_recovery (safe : Protected S.L S.b) (hq : q ∈ Good S.L S.b.region)
    (hT : 0 ≤ T) (hb : BoundedFamily S q v T) :
    ∃ y, Weak S q v T y ∧ (∀ z, Weak S q v T z → EqOn y z (Icc 0 T)) ∧
    ∃ C > (0:ℝ), ∃ B > (0:ℝ), ∃ ρ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) ρ,
      ∀ x, Motion (bulk S) r q v T x → ∀ t ∈ Icc 0 T, Enclosed S (x t) (y t) C (B*r) := by
  obtain ⟨y,hy⟩ := (original_iff safe hq hT).mpr hb
  obtain ⟨C,hc⟩ := bound_exists S.L S.b.compact
  obtain ⟨B,hB,ρ,hρ,hl⟩ := remove_guard (bulk S) hT hy
  refine ⟨y,hy,fun _ hz => Medium.unique hy hz,C,hc.1,B,hB,ρ,hρ,fun r hr x hx t ht => ?_⟩
  obtain ⟨z,hz,he⟩ := hl r hr.1 hr.2
  rw [motion_unique hx hz ht]
  exact all_labels hc (he t ht)

theorem ordinary_launch [FiniteDimensional ℝ H] (S : System H) (hv : Visible S.L S.b)
    (safe : Protected S.L S.b) (hq : q ∈ Good S.L S.b.region)
    (v d : H) {M : ℝ} (hM : 1 < M) (hr : 0 < r) :
    let W := launched (unweighted S hv) M v d
    W.inertia.weight = 0 ∧
    (∀ a, Reaction.mach (W.inlet.wind a - ⟪W.inlet.probe a,v⟫) = M) ∧
    (∃ x, ∀ T : ℝ, 0 ≤ T → Motion (bulk W) r q v T x) ∧
    (∀ T : ℝ, 0 ≤ T → ((∃ y, OrdinaryMotion (launched S M v d) q v T y) ↔
      Separated W q v T)) := by
  let W := launched (unweighted S hv) M v d
  refine ⟨physical_zero hv,launch_mach hM v d,guarded_path (S:=W) safe hr hq v,fun T ht => ?_⟩
  exact (exists_congr fun _ => ordinary_iff (launched S M v d) hv).trans
    (margin_iff (S:=W) hq ht)

/-- When recovery fails, the two witnesses can be taken at the same
instant on an actual solution for every sufficiently small strength. -/
theorem joint_failure (safe : Protected S.L S.b) (hq : q ∈ Good S.L S.b.region)
    (hT : 0 ≤ T) (hn : ¬ ∃ x, Weak S q v T x) (E : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ ρ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) ρ, ∃ x, Motion (bulk S) r q v T x ∧
      ∃ t ∈ Icc 0 T, E < guard S.L S.b (x t).1 ∧
        ∃ p ∈ S.b.region, vol S.L (x t).1 p < δ := by
  obtain ⟨M,hm⟩ := floor_bound S q v hq T hd
  obtain ⟨ρ,hρ,hs⟩ := (divergent_iff safe hq hT).mp hn (max E M)
  refine ⟨min ρ 1,lt_min hρ one_pos,fun r hr => ?_⟩
  obtain ⟨x,hx⟩ := guarded_path (S:=S) safe hr.1 hq v
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr.2
  obtain ⟨t,ht,he⟩ := hs r ⟨hr.1,hr₁⟩ x (hx T hT)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp he
  refine ⟨x,hx T hT,t,ht,h₁,?_⟩
  by_contra! h
  exact not_le_of_gt h₂ (hm r ⟨hr.1,hr₂⟩ x (hx T hT) t ht h)

end Kasumi.FreeBoundary.Medium.Global
end
#print axioms Kasumi.FreeBoundary.Medium.Global.exterior_protected
#print axioms Kasumi.FreeBoundary.Medium.Global.global_guard
#print axioms Kasumi.FreeBoundary.Medium.Global.separated_bounded
#print axioms Kasumi.FreeBoundary.Medium.Global.uniform_recovery
#print axioms Kasumi.FreeBoundary.Medium.Global.ordinary_launch
#print axioms Kasumi.FreeBoundary.Medium.Global.joint_failure
