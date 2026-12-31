import ImpactDiffuseFrontSymbol

/-!
Exact normal spectrum of the eighteen-row symbol on compatible planar variations. The two
transverse polarizations have the same speed. Entropy is advected with the material.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
open Interface (Caloric)
open Interface.Germ (Agrees)
open CrystalStability (vectorLine vector_zero vector_derivative affine_rate dot_derivative)
open Flow (Qty)
variable (D : Regime) {u : Caloric} (h v : Vec) (s S : ℝ) (a b : Vec) (c : ℝ)

theorem kernel_iff (hp : 0 < h 0) (hg : Agrees (caloric D) u (h 0) s) :
    planeKernel D u h v s S a b c ↔
      (∀ i, b i = crossingX h v S*a i) ∧
      (∀ i, acoustic D h i*a i = crossingX h v S*b i) ∧ crossingX h v S*c = 0 := by
  constructor
  · intro hw
    have hm : fixedMass h v S a b := hw .mass
    have ht := (internal_rate D h v s S a b c hp hg hm).unique (hw .caloric)
    rw [rhsX,add_eq_left] at ht
    exact ⟨fun i => (sub_eq_zero.mp
        ((strain_rate D (u:=u) h v s S a b c hm i).unique (hw (.strain i 0)))).symm,
      fun i => (sub_eq_zero.mp
        ((impulse_rate D h v s S a b c hp hg hm i).unique (hw (.impulse i)))).symm,
      (mul_eq_zero.mp ht).resolve_left (mul_pos D.B_pos (Real.exp_pos s)).ne'⟩
  rintro ⟨ha,hb,hc⟩ q
  have hm := (mass_iff h v S a b hp).mpr (ha 0)
  cases q with
  | mass => exact hm
  | column i => exact hasDerivAt_const 0 (ν i)
  | strain i k =>
    by_cases hk : k = 0
    · subst k
      exact (strain_rate D h v s S a b c hm i).congr_deriv (sub_eq_zero.mpr (ha i).symm)
    exact transverse_rate D h v s S a b c hm i k hk
  | impulse i =>
    exact (impulse_rate D h v s S a b c hp hg hm i).congr_deriv (sub_eq_zero.mpr (hb i).symm)
  | energy =>
    exact (energy_rate D h v s S a b c hp hg hm ha hb).congr_deriv (by rw [hc,mul_zero]; rfl)
  | caloric =>
    exact (internal_rate D h v s S a b c hp hg hm).congr_deriv (by rw [hc,mul_zero,add_zero]; rfl)

theorem polarized (hp : 0 < h 0) (hg : Agrees (caloric D) u (h 0) s) (i : Axis)
    (he : crossingX h v S^2 = acoustic D h i) : characteristic D u h v s S := by
  let f : Vec := Pi.single i 1
  have hn : f ≠ 0 := by
    intro hz
    have h₁ := congrFun hz i
    simp [f] at h₁
  refine ⟨f,crossingX h v S • f,0,.inl hn,
    (kernel_iff D h v s S _ _ _ hp hg).mpr ⟨fun _ => rfl,fun j => ?_,mul_zero _⟩⟩
  by_cases hk : j = i
  · subst j
    simp [f,←he,sq]
  simp [f,hk,Ne.symm hk]

theorem spectrum (hp : 0 < h 0) (hg : Agrees (caloric D) u (h 0) s) :
    characteristic D u h v s S ↔ crossingX h v S = 0 ∨
      crossingX h v S^2 = normalStiffness D h ∨ crossingX h v S^2 = D.k := by
  constructor
  · rintro ⟨f,g,d,hn,hk⟩
    obtain ⟨ha,hb,hc⟩ := (kernel_iff D h v s S f g d hp hg).mp hk
    by_cases hm : crossingX h v S = 0
    · exact Or.inl hm
    have hd : d = 0 := (mul_eq_zero.mp hc).resolve_left hm
    have hf : f ≠ 0 := by
      intro he
      have ht : g = 0 := funext fun i => by rw [ha,he,Pi.zero_apply,mul_zero]
      exact hn.elim (· he) (fun w => w.elim (· ht) (· hd))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
    have hr : crossingX h v S^2 = acoustic D h i := by
      apply mul_right_cancel₀ (show f i ≠ 0 from hi)
      rw [hb,ha,sq,mul_assoc]
    by_cases h₀ : i = 0
    · exact Or.inr (Or.inl (hr.trans (by rw [acoustic,if_pos h₀])))
    exact Or.inr (Or.inr (hr.trans (by rw [acoustic,if_neg h₀])))
  rintro (hm|hn|hs)
  · exact ⟨0,0,1,.inr (.inr one_ne_zero),(kernel_iff D h v s S _ _ _ hp hg).mpr
      ⟨fun _ => by simp,fun _ => by simp,by simp [hm]⟩⟩
  · exact polarized D h v s S hp hg 0 hn
  exact polarized D h v s S hp hg 1 hs

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.kernel_iff
#print axioms Kasumi.Impact.Atlas.DiffuseFront.polarized
#print axioms Kasumi.Impact.Atlas.DiffuseFront.spectrum
