import medium_collapse
import medium_limit

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Global
open Coupled hiding elastic
open Material Set Filter MeasureTheory
open scoped RealInnerProductSpace NNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Additional recoverable mechanical energy. The constitutive derivative
is paired with every velocity in the same test space as the original law. -/
structure Potential (S : System H) where
  value : H → ℝ
  force : H → H
  nonneg : ∀ {q}, q ∈ Good S.L S.b.region → 0 ≤ value q
  locally : ∀ {q}, q ∈ Good S.L S.b.region → NearLip value q
  regular : ∀ {q}, q ∈ Good S.L S.b.region → NearLip force q
  rate : ∀ {q v : ℝ → H} {t : ℝ},
    (∀ᶠ s in 𝓝 t, q s ∈ Good S.L S.b.region ∧ HasDerivAt q (v s) s ∧ ContinuousAt v s) →
      HasDerivAt (fun s => value (q s)) ⟪force (q t),v t⟫ t

variable {S : System H} (P : Potential S) (r : ℝ)

def Motion (q v : H) (T : ℝ) (x : ℝ → State H) : Prop :=
  x 0 = start q v ∧ ∀ t ∈ Icc 0 T,
    (x t).1 ∈ Good S.L S.b.region ∧
    HasDerivAt (fun s => (x s).1) (x t).2.1 t ∧
    (∃ a : H, HasDerivAt (fun s => (x s).2.1) a t ∧ ∀ w : H,
      bilinear S.inertia a w + work S.L S.b (x t).1 w + r * ⟪P.force (x t).1,w⟫ =
        ⟪applied S (x t).2.1 (x t).2.2,w⟫) ∧
    HasDerivAt (fun s => (x s).2.2) (changes S (x t).2.1 (x t).2.2) t

theorem original {q v : H} {T : ℝ} {x : ℝ → State H} :
    Motion P 0 q v T x ↔ Weak S q v T x := by
  simp only [Motion,Weak,TestMotion,zero_mul,add_zero]

def total (y : State H) := energy S y + r*P.value y.1

variable [CompleteSpace H]

def perturb (y : State H) : State H :=
  (0,solveMass S.inertia (P.force y.1),0)

def flow (y : State H) := field S y - r • perturb P y

theorem perturb_lip (y : State H) (hy : y ∈ valid S) : NearLip (perturb P) y := by
  have hf := (P.regular (q:=y.1) hy).comp
    (smooth_lip (f:=fun z : State H => z.1) (x:=y) contDiff_fst.contDiffAt)
  exact (NearLip.const 0).pair (((smooth_lip (f:=⇑(solveMass S.inertia))
    (solveMass S.inertia).contDiff.contDiffAt).comp hf).pair (.const 0))

theorem flow_lip (y : State H) (hy : y ∈ valid S) : NearLip (flow P r) y :=
  (field_lip S y hy).sub ((NearLip.const r).smul (perturb_lip P y hy))

theorem flow_eq (y : State H) :
    flow P r y = (y.2.1,solveMass S.inertia
      (applied S y.2.1 y.2.2 - stress S.L S.b y.1 - r • P.force y.1),
      changes S y.2.1 y.2.2) := by
  simp [flow,field,perturb,acceleration,map_sub,map_smul]

theorem solve_acceleration (y : State H) (hy : y ∈ valid S) (a : H) :
    (∀ w, bilinear S.inertia a w + work S.L S.b y.1 w + r * ⟪P.force y.1,w⟫ =
      ⟪applied S y.2.1 y.2.2,w⟫) ↔ a = (flow P r y).2.1 := by
  rw [flow_eq]
  change _ ↔ a = solveMass S.inertia
    (applied S y.2.1 y.2.2 - stress S.L S.b y.1 - r • P.force y.1)
  constructor
  · intro h
    apply solve_unique
    intro w
    rw [inner_sub_left,inner_sub_left,real_inner_smul_left,stress_work S.L S.b (q:=y.1) hy w]
    have z := (h w).symm
    rw [z,add_sub_right_comm,add_sub_cancel_right,add_sub_cancel_right]
  · intro h w
    rw [h,solve_work,inner_sub_left,inner_sub_left,real_inner_smul_left,stress_work S.L S.b (q:=y.1) hy w]
    ring

variable {P r} {q v : H} {T t : ℝ} {x y : ℝ → State H}

theorem motion_iff : Motion P r q v T x ↔ Path (flow P r) (valid S) (start q v) T x := by
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨hi,fun s hs => ?_⟩
    obtain ⟨hg,hq,⟨a,hv,ha⟩,hz⟩ := h s hs
    have he := (solve_acceleration P r (x s) hg a).mp ha
    rw [flow_eq] at he ⊢
    exact ⟨hg,hq.prodMk ((hv.congr_deriv he).prodMk hz)⟩
  · rintro ⟨hi,h⟩
    refine ⟨hi,fun s hs => ?_⟩
    obtain ⟨hg,hd⟩ := h s hs
    have hv := first_rate (second_rate hd)
    rw [flow_eq] at hd
    exact ⟨hg,first_rate hd,⟨_,hv,(solve_acceleration P r (x s) hg _).mpr rfl⟩,
      second_rate (second_rate hd)⟩

theorem motion_unique (hx : Motion P r q v T x) (hy : Motion P r q v T y) :
    EqOn x y (Icc 0 T) :=
  path_unique (flow_lip P r) (motion_iff.mp hx) (motion_iff.mp hy)

end Kasumi.FreeBoundary.Medium.Global
end
#print axioms Kasumi.FreeBoundary.Medium.Global.original
#print axioms Kasumi.FreeBoundary.Medium.Global.perturb_lip
#print axioms Kasumi.FreeBoundary.Medium.Global.flow_lip
#print axioms Kasumi.FreeBoundary.Medium.Global.flow_eq
#print axioms Kasumi.FreeBoundary.Medium.Global.solve_acceleration
#print axioms Kasumi.FreeBoundary.Medium.Global.motion_iff
#print axioms Kasumi.FreeBoundary.Medium.Global.motion_unique
