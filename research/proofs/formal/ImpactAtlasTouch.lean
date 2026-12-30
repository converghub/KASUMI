import ImpactAtlasGraph

/-! On a C¹ graph, any other graph meeting it is cut transversely by the
first graph's coordinate fibre almost everywhere on the meeting set.
This also holds on positive-area coincidences, without assumptions on the
intersection. The exceptional fibres have isolated zeros in a second slicing. -/
noncomputable section
namespace Kasumi.Impact.Atlas
open Coupled MeasureTheory Set Filter
open scoped Topology

theorem countable_simple {A : Set ℝ} (f : ℝ → ℝ)
    (ha : ∀ t ∈ A, f t = 0 ∧ HasDerivAt f 1 t) : A.Countable := by
  have h (t : ℝ) (ht : t ∈ A) : {t} ∈ 𝓝[A] t := by
    have k := eventually_nhdsWithin_iff.mp
      ((ha t ht).2.eventually_ne (c := 0) one_ne_zero)
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [k] with u hu h
    by_contra hn
    exact hu hn (ha u h).1
  obtain ⟨t,_,hc,hb⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x : ℝ => {x}) h
  exact hc.mono (by simpa using hb)

theorem ins_deriv (i : Axis) (a : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun u => ins i u a) (Pi.single i 1 : Vec) t := by
  apply hasDerivAt_pi.mpr
  intro k
  by_cases e : k = i
  · subst k
    simp only [ins_self,Pi.single_eq_same]
    exact hasDerivAt_id' t
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
  simp only [Pi.single_eq_of_ne e,ins_other]
  exact hasDerivAt_const t _

variable (g p : Graph)

theorem face_deriv (i : Axis) (a : Fin 2 → ℝ) (t : ℝ) :
    ∃ m : ℝ, HasDerivAt (fun u => face g (ins i u a))
      (m • basis g.n + basis (g.n.succAbove i)) t := by
  have h := ((g.smooth.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t
    (ins_deriv i a t))
  refine ⟨fderiv ℝ g.height (ins i t a) (Pi.single i 1),hasDerivAt_pi.mpr fun k => ?_⟩
  by_cases he : k = g.n
  · subst k
    simp only [face,ins_self,Pi.add_apply,Pi.smul_apply,basis,Pi.single_eq_same,
      Pi.single_eq_of_ne (g.n.succAbove_ne i).symm,smul_eq_mul,mul_one,add_zero]
    exact h
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
  by_cases e : j = i
  · subst j
    simp only [face,ins_other,ins_self,Pi.add_apply,Pi.smul_apply,basis,Pi.single_eq_same,
      Pi.single_eq_of_ne he,smul_eq_mul,mul_zero,zero_add]
    exact hasDerivAt_id' t
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq e
  have ne : g.n.succAbove (i.succAbove l) ≠ g.n.succAbove i :=
    fun q => e (Fin.succAbove_right_injective q)
  simp only [face,ins_other,Pi.add_apply,Pi.smul_apply,basis,Pi.single_eq_of_ne he,
    Pi.single_eq_of_ne ne,smul_eq_mul,mul_zero,zero_add]
  exact hasDerivAt_const t _

theorem touch :
    ∀ᵐ y ∂volume, level p (face g y) = 0 → dx g.n (level p) (face g y) ≠ 0 := by
  by_cases h : p.n = g.n
  · exact Eventually.of_forall fun y _ => by rw [←h,transverse]; exact one_ne_zero
  obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq h
  let A := {y | level p (face g y) = 0} ∩ {y | dx g.n (level p) (face g y) = 0}
  have ha : MeasurableSet A :=
    (isClosed_eq ((level_smooth p).continuous.comp (face_cont g)) continuous_const).measurableSet.inter
      (isClosed_eq ((normal_cont p g.n).comp (face_cont g)) continuous_const).measurableSet
  have hn : volume A = 0 := by
    refine null_by_fibres i ha fun a => countable_simple
      (fun u => level p (face g (ins i u a))) fun t ht => ⟨ht.1,?_⟩
    obtain ⟨m,hm⟩ := face_deriv g i a t
    have hd := ((level_smooth p).differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t hm
    apply hd.congr_deriv
    rw [map_add,map_smul,hi]
    change m • dx g.n (level p) _ + dx p.n (level p) _ = _
    rw [show dx g.n (level p) (face g (ins i t a)) = 0 from ht.2,transverse,smul_zero,zero_add]
  exact (measure_zero_iff_ae_nmem.mp hn).mono fun _ he a b => he ⟨a,b⟩

end Kasumi.Impact.Atlas
#print axioms Kasumi.Impact.Atlas.countable_simple
#print axioms Kasumi.Impact.Atlas.ins_deriv
#print axioms Kasumi.Impact.Atlas.face_deriv
#print axioms Kasumi.Impact.Atlas.touch
