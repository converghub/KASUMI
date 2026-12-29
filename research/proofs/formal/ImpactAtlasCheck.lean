import ImpactAtlasVolume
import ImpactAtlasInterior

/-! One scalar per equation suffices for a bounded cell. Equality is tested over the reals. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Control
open Coupled MeasureTheory Set Filter
open scoped Topology

variable {α : Type}

theorem account_factor (p : Patch α) (V : α → Scalar) (F : Edge α → ℝ)
    (φ : Scalar) (r : ℝ) :
    account V F p (fun x => φ x * r) = account V F p φ * r := by
  induction p generalizing φ with
  | leaf a =>
    simp only [account,volumeTerm,←mul_assoc,integral_mul_const]
  | split g l u hl hu =>
    have e (B : Set X) : B.indicator (fun x => φ x * r) = fun x => B.indicator φ x * r := by
      ext x
      by_cases hx : x ∈ B <;> simp [hx]
    simp only [account,splice,e,hl,hu,area,←mul_assoc,integral_mul_const,add_mul]

variable {p : Patch α} {V : α → Scalar} {F : Edge α → ℝ}
    {C : α → Current} {ws : List Wall}

theorem interior_probe {φ : Scalar} (hp : Test φ) (hs : tsupport φ ⊆ cell ws) :
    ∃ r : ℝ, 0 < r ∧ InteriorProbe ws (fun x => φ x * r) := by
  obtain ⟨M,hm⟩ := (nice hp.smooth.continuous).bound_all hp.cpt
  have he : 0 < max M 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨(max M 1)⁻¹,inv_pos.mpr he,⟨hp.smooth.mul contDiff_const,hp.cpt.mul_right⟩,
    tsupport_mul_subset_left.trans hs,fun x => ?_⟩
  rw [abs_mul,abs_of_pos (inv_pos.mpr he),←div_eq_mul_inv,div_le_one he,←Real.norm_eq_abs]
  exact (hm x).trans (le_max_left _ _)

theorem single_check (hk : IsCompact (closure (cell ws)))
    (hc : Smooth p C) (hv : Every (fun a => Nice (V a)) p) (hf : RegularFaces F p) :
    certificate p C V F (unit ws) = 0 ↔
      WeakOn (cell ws) (readout p C) (account V F p) := by
  have h := max_inside hk hc hv hf
  constructor
  · intro he φ hp hs
    obtain ⟨r,hr,hu⟩ := interior_probe hp hs
    have hx : defect p C V F (fun x => φ x * r) = 0 :=
      abs_nonpos_iff.mp ((h.1 ⟨_,hu,rfl⟩).trans_eq he)
    rw [defect_exact hc hv hf hu.1,account_factor,←defect_exact hc hv hf hp] at hx
    exact (mul_eq_zero.mp hx).resolve_right hr.ne'
  intro hw
  apply le_antisymm
  · apply h.2
    rintro _ ⟨φ,hp,rfl⟩
    exact (abs_eq_zero.mpr (hw φ hp.1 hp.2.1)).le
  have he : InteriorProbe ws 0 := by
    refine ⟨⟨contDiff_const,HasCompactSupport.zero⟩,?_,fun _ => by simp⟩
    change closure (Function.support (0 : Scalar)) ⊆ _
    simp
  exact (abs_nonneg _).trans (h.1 ⟨0,he,rfl⟩)

open Flow
variable {I : Type} [Fintype I]

theorem all_checks {p : Mesh I} {J : Loads I} (hk : IsCompact (closure (cell ws)))
    (hc : RegularData p J) :
    (∀ i q, bound p J i q (unit ws) = 0) ↔ Distribution p J (cell ws) :=
  forall_congr' fun i => forall_congr' fun q =>
    single_check hk (hc.fluxes i q) (hc.bulk i q) (hc.faces i q)

theorem all_iff {p : Mesh I} {J : Loads I} (hk : IsCompact (closure (cell ws)))
    (hc : RegularData p J) (hb : OnBulk Admissible p (cell ws)) (ht : OnEdges Tags p (cell ws)) :
    (∀ i q, bound p J i q (unit ws) = 0) ↔ Local p J (cell ws) :=
  (all_checks hk hc).trans (system_iff (cell_open ws) hc hb ht)

end Kasumi.Impact.Atlas.Control
#print axioms Kasumi.Impact.Atlas.Control.account_factor
#print axioms Kasumi.Impact.Atlas.Control.interior_probe
#print axioms Kasumi.Impact.Atlas.Control.single_check
#print axioms Kasumi.Impact.Atlas.Control.all_checks
#print axioms Kasumi.Impact.Atlas.Control.all_iff
