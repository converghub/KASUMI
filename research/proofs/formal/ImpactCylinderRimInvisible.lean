import ImpactCylinderRimCone

/-! Every transcript of fewer than four half-chamber queries has a local
null direction in the physically admissible set, even at rest. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Cylinder
open Coupled MeasureTheory Set Filter PhaseAffine Surface

open scoped Topology
open Rim (Arc)

variable {x y : Quartet} {d : Arc} {T h L : ℝ}

theorem near_data (hx : AdmissibleData d T h L x) :
    ∀ᶠ z in 𝓝 x, AdmissibleData d T h L z := by
  have hA := hx.side.trans hx.main
  have hB := hx.side
  have hR : ContinuousAt (recoveredRadius h) x := by
    unfold recoveredRadius
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    exact (by positivity : 2*x 2*x 3 ≠ 0)
  have h₂ : ContinuousAt (fun z : Quartet => z 2) x := (continuous_apply _).continuousAt
  have h₃ : ContinuousAt (fun z : Quartet => z 3) x := (continuous_apply _).continuousAt
  filter_upwards [h₃.eventually (eventually_gt_nhds hB),
    (h₂.sub h₃).eventually (eventually_gt_nhds (sub_pos.mpr hx.main)),
    hR.eventually (eventually_gt_nhds hx.lower),hR.eventually (eventually_lt_nhds hx.upper),
    h₂.eventually (eventually_lt_nhds hx.headroom)] with z h₁ h₂' h₃' h₄ h₅
  exact ⟨h₁,sub_pos.mp h₂',h₃',h₄,h₅⟩

theorem data_line (hx : AdmissibleData d T h L x) (y : Quartet)
    {N : Set Quartet} (hn : N ∈ 𝓝 x) :
    ∃ t : ℝ, 0 < t ∧ AdmissibleData d T h L (x+t • y) ∧ x+t • y ∈ N := by
  have hc : Continuous fun t : ℝ => x + t • y := by fun_prop
  have ht : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) (𝓝 x) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact (eventually_mem_nhdsWithin.and
    (ht.eventually ((near_data hx).and (eventually_mem_set.mpr hn)))).exists

theorem read_add (x y : Quartet) (q : Query) :
    readPacket (x+y) q = readPacket x q + readPacket y q := by
  simp only [readPacket,Pi.add_apply]
  ring

theorem read_scale (t : ℝ) (x : Quartet) (q : Query) :
    readPacket (t • x) q = t * readPacket x q := by
  simp only [readPacket,Pi.smul_apply,smul_eq_mul]
  ring

def halfMap {n : ℕ} (Q : Fin n → Query) : Quartet →ₗ[ℝ] (Fin n → ℝ) where
  toFun := fun x i => readPacket x (Q i)
  map_add' := fun x y => funext fun _ => read_add x y _
  map_smul' := fun t x => funext fun _ => read_scale t x _

theorem packet_kernel {n : ℕ} (hn : n < 4) (Q : Fin n → Query) :
    ∃ y : Quartet, y ≠ 0 ∧ ∀ i, readPacket y (Q i) = 0 := by
  by_contra! h
  have hi : Function.Injective (halfMap Q) := by
    intro x y he
    by_contra hxy
    obtain ⟨j,hj⟩ := h (x-y) (sub_ne_zero.mpr hxy)
    exact hj (congrFun (show halfMap Q (x-y) = 0 by rw [map_sub,he,sub_self]) j)
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  simp [Quartet,Four] at hr
  omega

end Kasumi.Impact.Atlas.Cylinder
#print axioms Kasumi.Impact.Atlas.Cylinder.near_data
#print axioms Kasumi.Impact.Atlas.Cylinder.data_line
#print axioms Kasumi.Impact.Atlas.Cylinder.read_add
#print axioms Kasumi.Impact.Atlas.Cylinder.read_scale
#print axioms Kasumi.Impact.Atlas.Cylinder.packet_kernel
