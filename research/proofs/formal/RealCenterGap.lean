import RealCenterBand

/-! Every point of the two closed intervals occurs, with the same two extremes for all gap widths. -/
namespace Kasumi.Condition.RealCenter
open Cut Fiber Filter Topology

open Buried Buried.Hermite PressureScan BuriedFV
variable (D : ℝ) (g : ℝ → ℝ) (y₀ α : ℝ)
variable (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)
variable {A : Train pairRange} {c x y z K : ℝ} {k v : ℚ}

def observation (v : ℚ) := tests (plain tripleData) [gauge v]

theorem gauge_equiv (v : ℚ) : Conforms (a:=pairRange) D g y₀ α (plain tripleData) (observation v)=
    MeasuredPrefix D g y₀ α tripleData [gauge v] :=
  funext fun _ => propext ((calibrated D g y₀ α (plain_basis triple_basis)).symm.trans
    (unrestricted D g y₀ α triple_basis))

theorem product_gap (hv : 0≤v) (x : ℝ) :
    Legal (matrices (plain tripleData)) (observation v) (limitsQ (plain tripleData)) x ↔
      x∈Set.Icc (486:ℝ) 490 ∧ (v:ℝ)≤|x-488| := by
  rw [conforms_iff 0 (fun _ => 0) 0 0 (plain_basis triple_basis),gauge_equiv]
  constructor
  · rintro ⟨A,h,rfl⟩
    have hh : Fixed 0 (fun _ => 0) 0 0 A := ⟨h.1,h.2.1⟩
    have hx := bounded_deviation _ _ _ _ hh
    unfold deviation at hx
    exact ⟨by constructor <;> linarith only [hx.1,hx.2],
      (gauge_match _ _ _ _ hh hv).mp (h.2.2 _ List.mem_cons_self)⟩
  rintro ⟨hx,hv'⟩
  have hc : x-488∈Set.Icc (-2:ℝ) 2 := by constructor <;> linarith only [hx.1,hx.2]
  obtain ⟨A,hA,ha⟩ := realize_deviation 0 (fun _ => 0) 0 0 hc
  have hb := (gauge_match _ _ _ _ hA hv).mpr (by rwa [ha])
  refine ⟨A,⟨hA.1,hA.2,List.forall_mem_cons.mpr ⟨hb,by simp⟩⟩,?_⟩
  unfold deviation at ha
  linarith only [ha]

theorem gauge_ends (hv : v∈Set.Icc (0:ℚ) 2) :
    Extremes (plain tripleData) (observation v) 486 490 := by
  have hh : (v:ℝ)≤2 := by exact_mod_cast hv.2
  constructor
  · exact ⟨(product_gap hv.1 _).mpr (by norm_num;exact hh),
      fun x hx => ((product_gap hv.1 _).mp hx).1.1⟩
  exact ⟨(product_gap hv.1 _).mpr (by norm_num;exact hh),
    fun x hx => ((product_gap hv.1 _).mp hx).1.2⟩

end Kasumi.Condition.RealCenter
#print axioms Kasumi.Condition.RealCenter.gauge_equiv
#print axioms Kasumi.Condition.RealCenter.product_gap
#print axioms Kasumi.Condition.RealCenter.gauge_ends
