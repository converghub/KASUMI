import ImpactHullBranch

/-! Both thermal channels and at least three independent numerical observations must actually be acquired. The dimension obstruction applies to distinct questions. -/
noncomputable section
namespace Kasumi.Impact.Port.Hull.Acquisition
open Cone Set
open Atlas.Realization (Admissible Tail)
open Atlas.Cylinder hiding Pattern
open Design (Grid)

local notation "Sensor" => Design.Channel
variable {T p B : ℝ} {n : ℕ} {x z : Heat} {y w e : Sensor → ℝ}
variable {tree : Survey Sensor n} {Q : Type}


variable {qs : List Sensor}

theorem chambers (hr : Function.Injective (route T p qs)) :
    .flat ∈ qs ∧ .wide ∈ qs := by
  classical
  let f (a : ℝ) : Heat := ![-(1+a),0,0,0,1]
  have hw (a : ℝ) : ¬ ∀ i ∈ qs, Design.response T p (f a) i = 0 := by
    intro he
    have hz : route T p qs (f a) = 0 := funext fun i => he _ (List.get_mem _ i)
    have hk : f a = 0 := hr (hz.trans (map_zero _).symm)
    exact one_ne_zero (congrFun hk 4)
  constructor
  · by_contra hn
    apply hw p
    intro i hi
    cases i with
    | flat => exact (hn hi).elim
    | wide => simp [Design.response,Design.distribution,f]; ring
    | output d => simp [Design.response,threshold,f]
  by_contra hn
  apply hw 0
  intro i hi
  cases i with
  | wide => exact (hn hi).elim
  | flat => simp [Design.response,Design.distribution,f]
  | output d => simp [Design.response,threshold,f]

def grids (qs : List Sensor) := qs.filterMap (fun i => match i with
  | .output d => some d
  | _ => none)

def variation : Triple →ₗ[ℝ] Heat where
  toFun z := ![0,z 0,z 1,z 2,-(z 0+z 1+z 2)]
  map_add' := by intro x y; ext i; fin_cases i <;> simp; ring
  map_smul' := by intro t x; ext i; fin_cases i <;> simp; ring

def probes (T p : ℝ) (qs : List Sensor) : Triple →ₗ[ℝ] Fin (grids qs).length → ℝ :=
  LinearMap.pi fun i => (Design.scalar T p (.output ((grids qs).get i))).comp variation

theorem independent (hr : Function.Injective (route T p qs)) :
    Function.Injective (probes T p qs) := by
  intro x y h
  have hz (a : Triple) : Design.distribution (variation a) = 0 := by
    simp [Design.distribution,variation]
    ring
  have hv : variation x = variation y := by
    apply hr
    ext i
    change Design.response T p (variation x) (qs.get i) =
      Design.response T p (variation y) (qs.get i)
    have hm := List.get_mem qs i
    generalize qs.get i = a at hm ⊢
    cases a with
    | flat | wide => rw [Design.response,Design.response,hz,hz]; rfl
    | output d =>
      have hd : d ∈ grids qs := List.mem_filterMap.mpr ⟨.output d,hm,rfl⟩
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp hd
      rw [←hj]
      exact congrFun h j
  ext i
  fin_cases i
  · exact congrFun hv 1
  · exact congrFun hv 2
  exact congrFun hv 3

theorem three (hr : Function.Injective (route T p qs)) : 3 ≤ (grids qs).length := by
  have he := LinearMap.finrank_le_finrank_of_injective (independent hr)
  simpa [Triple] using he

end Kasumi.Impact.Port.Hull.Acquisition
#print axioms Kasumi.Impact.Port.Hull.Acquisition.chambers
#print axioms Kasumi.Impact.Port.Hull.Acquisition.independent
#print axioms Kasumi.Impact.Port.Hull.Acquisition.three
