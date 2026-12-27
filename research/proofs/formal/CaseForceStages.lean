import CaseForceCheck
import CaseForceEdge
import CaseForceWeak

/-! One weak drag coefficient vector, two mathematically specified targets.
The side table indexes the triangles contributing to each free face. -/
noncomputable section
namespace Kasumi.CaseForce.Patch.Snapshot
open Kasumi.PressureWork Kasumi.CaseForce.Binary64

theorem sided (e : Fin 45) :
    C.inc.dst e = (plus e).1.castSucc ∧ C.inc.src e = targetSrc e := by
  exact of_decide_eq_true ((every_eq _).mp incidence_checks e)

theorem oriented (i : Fin 40) (a b : Fin 3) :
    0 < orient (tri i) * (jac (tri i) a b + jac (tri i) b a) := by
  have h := (every_eq _).mp orientation_checks i
  simp only [checked,every_eq,decide_eq_true_eq] at h
  exact h a b

theorem demand_integral (i : Fin 40) :
    (demand i.castSucc : ℝ) * 2^163 = -(fluxScale:ℝ) * integrated (tri i) := by
  have h : (demand i.castSucc : ℝ) * (6 * 2^163) =
      -(fluxScale:ℝ) * (netFlux (tri i) : ℝ) := by
    exact_mod_cast of_decide_eq_true ((every_eq _).mp net_checks i)
  rw [net_integral] at h
  linarith only [h]

def weakSide (s : Fin 40 × Fin 3) : ℝ :=
  ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..(1-x), skew (tri s.1) s.2 x y

def reaction (e : Fin 45) : ℝ :=
  weakSide (plus e) - match minus e with
    | some s => weakSide s
    | none => 0

theorem signed_integral (e : Fin 45) : (signedLoad e:ℝ) = 480 * reaction e := by
  unfold signedLoad reaction weakSide
  cases minus e <;> simp only [Int.cast_sub,Int.cast_zero,load_weak] <;> ring

theorem drag_integral (e : Fin 45) :
    (C.l e:ℝ) * 2^56 = (unitL:ℝ) * reaction e := by
  have h : (C.l e:ℝ) * (480 * 2^56) = (unitL:ℝ) * (signedLoad e:ℝ) := by
    exact_mod_cast of_decide_eq_true ((every_eq _).mp force_checks e)
  rw [signed_integral] at h
  linarith only [h]

theorem valid_graph : valid C := accept_weights C Drag.positive
theorem balanced : checks D := accept_flows D residual_checks Drag.adjoint_load
theorem negative : margin D := accept_margin D size_check

theorem minimum_correction :
    B (model C valid_graph) (exact D valid_graph) = vec demand ∧
    ∀ f, B (model C valid_graph) f=vec demand →
      (sqN (R (model C valid_graph)) f ≤ sqN (R (model C valid_graph)) (exact D valid_graph) ↔
        exact D valid_graph=f) :=
  least C demand route valid_graph balanced


/-- Linear change of the frozen weak drag, in dimensionless force units.
The trial correction z already uses physical face units. The minimizer
k is still expressed in the integer flow lattice. -/
def gap (k z : Vec (Fin 45)) : ℝ :=
  ∑ e, reaction e / 2^56 * (z e - k e / (fluxScale:ℝ))

theorem rescale (l F A f x z y : ℝ) (hf : F ≠ 0) (h : l * 2^56 = A * f) :
    A*F*(f / 2^56 * (z - (y-x) / F)) = l * (x + F*z - y) := by
  field_simp
  linear_combination F*(y-x-F*z)*h

theorem read_reaction (c : Input (Fin 41) (Fin 45)) (hw : valid c) (hl : c.l = C.l)
    (z : Vec (Fin 45)) :
    unitL * (fluxScale:ℝ) * gap (exact c hw - vec c.u) z = response c hw z := by
  rw [gap,response,dot_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply rescale _ _ _ _ _ _ _ flux_pos.ne'
  simpa only [vec,hl] using drag_integral e

def oldIdeal := exact C valid_graph - vec C.u
def exactIdeal := exact D valid_graph - vec D.u

theorem exact_origin : exactIdeal = exact D valid_graph := by
  have zero : vec D.u = 0 := by ext; simp [D,rebase,vec]
  rw [exactIdeal,zero,sub_zero]

theorem scale_positive : 0 < (unitL:ℝ) * fluxScale := by
  apply mul_pos _ flux_pos
  norm_num [unitL]

theorem reference_shift (z w : Vec (Fin 45)) :
    gap exactIdeal z - gap oldIdeal z = gap exactIdeal w - gap oldIdeal w := by
  simp only [gap,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem neg_scale (x : ℝ) :
    (unitL:ℝ) * fluxScale * x < 0 ↔ x < 0 := by
  constructor
  · intro h
    by_contra! he
    exact (not_lt.mpr (mul_nonneg scale_positive.le he)) h
  · exact mul_neg_of_pos_of_neg scale_positive

theorem signs_at_exact_change :
    0 < gap oldIdeal (difference64 C) ∧ gap exactIdeal (difference64 C) < 0 := by
  have before' := (uniform_negative C demand route valid_graph drag_offset
      drag_reversal.2.2.2.2.2 balanced negative).1
  constructor
  · apply (mul_pos_iff_of_pos_left scale_positive).mp
    rw [oldIdeal,read_reaction C _ rfl,response_before]
    exact Drag.cylinder_reversal.2.2.1
  · apply (neg_scale _).mp
    rw [exactIdeal,read_reaction D _ rfl,←same_subtraction C demand route,response_before]
    exact before'

theorem strict_shift (z : Vec (Fin 45)) : gap exactIdeal z < gap oldIdeal z := by
  rw [←sub_neg,reference_shift z (difference64 C)]
  exact sub_neg.mpr (signs_at_exact_change.2.trans signs_at_exact_change.1)


/-- In the stored graph the two faithful choices give opposite signs.
After exact reintegration of the same P2 field both choices give a
strictly negative gap, as does exact subtraction. -/
theorem two_targets :
    (∀ e, RoundEven (difference64 C e) (written64 C e)) ∧
    Tie (difference64 C 9) (written64 C 9) (other C 1 9) ∧
    0 < gap oldIdeal (difference64 C) ∧
    gap exactIdeal (difference64 C) < 0 ∧
    ∀ z, (∀ e, Faithful (difference64 C e) (z e)) →
      (gap oldIdeal z < 0 ↔ z = written64 C) ∧
      (0 < gap oldIdeal z ↔ z = other C 1) ∧ gap exactIdeal z < 0 := by
  have h : Split C valid_graph 1 := drag_reversal.2.2.2.2.2
  refine ⟨h.1,drag_reversal.2.2.2.1,signs_at_exact_change.1,
    signs_at_exact_change.2,fun z hz => ?_⟩
  obtain ⟨a,b⟩ := h.2.2.2.2.2.2.2 z hz
  have hd := (uniform_negative C demand route valid_graph drag_offset h balanced negative).2 z hz
  rw [←neg_scale (gap oldIdeal z),←mul_pos_iff_of_pos_left scale_positive,
      ←neg_scale (gap exactIdeal z),oldIdeal,exactIdeal,read_reaction C _ rfl,
      read_reaction D _ rfl]
  exact ⟨a,b,hd⟩


end Kasumi.CaseForce.Patch.Snapshot
#print axioms Kasumi.CaseForce.Patch.Snapshot.sided
#print axioms Kasumi.CaseForce.Patch.Snapshot.oriented
#print axioms Kasumi.CaseForce.Patch.Snapshot.demand_integral
#print axioms Kasumi.CaseForce.Patch.Snapshot.signed_integral
#print axioms Kasumi.CaseForce.Patch.Snapshot.drag_integral
#print axioms Kasumi.CaseForce.Patch.Snapshot.valid_graph
#print axioms Kasumi.CaseForce.Patch.Snapshot.balanced
#print axioms Kasumi.CaseForce.Patch.Snapshot.negative
#print axioms Kasumi.CaseForce.Patch.Snapshot.minimum_correction
#print axioms Kasumi.CaseForce.Patch.Snapshot.rescale
#print axioms Kasumi.CaseForce.Patch.Snapshot.read_reaction
#print axioms Kasumi.CaseForce.Patch.Snapshot.exact_origin
#print axioms Kasumi.CaseForce.Patch.Snapshot.scale_positive
#print axioms Kasumi.CaseForce.Patch.Snapshot.reference_shift
#print axioms Kasumi.CaseForce.Patch.Snapshot.neg_scale
#print axioms Kasumi.CaseForce.Patch.Snapshot.signs_at_exact_change
#print axioms Kasumi.CaseForce.Patch.Snapshot.strict_shift
#print axioms Kasumi.CaseForce.Patch.Snapshot.two_targets
