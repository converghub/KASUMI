import echo_trace
import echo_reservoir
import bath_diagnostic

/-! Transverse water velocity at the dynamically selected shock.
The particle coordinate is oriented toward the gas, opposite to the
packet label. Compression changes the spatial derivative even though
the same particle velocity is transported on both sides. -/
noncomputable section
namespace Kasumi.Echo
open Set Filter MeasureTheory Kasumi.Bath Kasumi.Antiplane
open scoped Topology

def crossVelocity (u : Flow) (x : ℝ) := 2*sectionV u (-x)

def spatialVelocity (a : Signal) (u : Flow) (y : ℝ) :=
  crossVelocity u (Function.invFun (fun x => x + move a (1/16) x) y)

theorem cross_probe (a : Signal) {c : Release.Branch} {β : ℝ} {A : ℝ → ℝ} {u : Flow}
    (hβ : β ∈ slab) (h : PacketRun c β A u) :
    let X := front a (1/16)
    let s := -2*probeCurl (waterV u (1/16)) (-X)
    HasDerivAt (crossVelocity u) s X ∧ 1/8 ≤ s := by
  let X := front a (1/16)
  have hx : 1+2*(-X) ∈ Ioo (0.87:ℝ) 0.925 := by
    have hw := front_window a (show (1:ℝ)/16 ∈ slab by norm_num [slab])
    unfold X
    constructor <;> linarith only [hw.1,hw.2]
  have hc : Continuous (fun x : ℝ => 1+2*x) := by fun_prop
  have hh : ∀ᶠ x in 𝓝 (-X), 1+2*x ∈ Ioo (0.87:ℝ) 0.925 :=
    hc.continuousAt.eventually (isOpen_Ioo.mem_nhds hx)
  have hp : HasDerivAt (sectionV u) (probeCurl (waterV u (1/16)) (-X)) (-X) := by
    apply (probe_deriv _ _).congr_of_eventuallyEq
    filter_upwards [hh] with x hX
    exact (exact_quartic hβ h _ ⟨hX.1.le,hX.2.le⟩).symm
  obtain ⟨ha,hb⟩ := slope_limit hx (exact_quartic hβ h)
    (fun _ _ hy hw => water_slope hβ h hy hw)
  have hm : HasDerivAt (fun x : ℝ => 1+2*x) 2 (-X) := by
    simpa using ((hasDerivAt_id' (-X)).const_mul 2).const_add 1
  have hv : HasDerivAt (sectionV u) (deriv (waterV u (1/16)) (1+2*(-X))*2) (-X) :=
    ha.comp (-X) hm
  constructor
  · apply ((hp.comp X (hasDerivAt_id' X).neg).const_mul 2).congr_deriv
    ring
  · change 1/8 ≤ -2*probeCurl (waterV u (1/16)) (-X)
    rw [hp.unique hv]
    linarith only [hb]

theorem spatial_traces (a : Signal) {u : Flow} {s : ℝ}
    (hv : HasDerivAt (crossVelocity u) s (front a (1/16))) :
    let X := front a (1/16)
    let J := 1-squeeze (a.a (foot a 1 (1/16)))
    HasDerivWithinAt (spatialVelocity a u) s (Ici X) X ∧
    HasDerivWithinAt (spatialVelocity a u) (s/J) (Iic X) X := by
  let X := front a (1/16)
  let f : ℝ → ℝ := fun x => x + move a (1/16) x
  let F := continued a (1/16)
  let g := Function.invFun F
  have h₀ : (0:ℝ) ≤ 1/16 := by norm_num
  have hx : 0 < X := by
    unfold X
    exact lt_of_lt_of_le (by norm_num) (front_window a
      (show (1:ℝ)/16 ∈ slab by norm_num [slab])).1
  have hg (y : ℝ) : F (g y) = y := Function.rightInverse_invFun (continued_onto a _) y
  have hf : F X = X := by unfold F X; rw [continued,travel_front a h₀,add_zero]
  have hfix : g X = X := (continued_strict a _).injective ((hg X).trans hf.symm)
  have hi : Function.Injective f := (strict_map a _).injective
  constructor
  · apply hv.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (show X ∈ Ici X from le_refl X)
    filter_upwards [self_mem_nhdsWithin] with y hy
    have he : f y = y := by dsimp [f]; rw [(ahead_front a h₀ hy).1,add_zero]
    have hi' : Function.invFun f y = y :=
      (congrArg (Function.invFun f) he.symm).trans (Function.leftInverse_invFun hi y)
    exact congrArg (crossVelocity u) hi'
  · have hv' : HasDerivAt (crossVelocity u) s (g X) := by rwa [hfix]
    have hd : HasDerivAt (fun y => crossVelocity u (g y))
        (s/(1-squeeze (a.a (foot a 1 (1/16))))) X := by
      rw [div_eq_mul_inv]
      exact hv'.comp X (continued_inverse_deriv a hx h₀)
    apply hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (show X ∈ Iic X from le_refl X)
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hxy : g y ≤ X := (continued_strict a (1/16)).le_iff_le.mp (by
      change F (g y) ≤ F X
      rw [hg,hf]
      exact hy)
    have he : f (g y) = y := by
      change g y + travel a (1/16) (min (g y) X) = _
      rw [min_eq_left hxy]
      exact hg y
    have hi' : Function.invFun f y = g y :=
      (congrArg (Function.invFun f) he.symm).trans (Function.leftInverse_invFun hi (g y))
    exact congrArg (crossVelocity u) hi'

/-- The shock amplifies a strictly positive curl. Both traces are
derivatives in the current physical coordinate at the same location. -/
theorem dynamic_curl (a : Signal) {c : Release.Branch} {β : ℝ} {A : ℝ → ℝ} {u : Flow}
    (hβ : β ∈ slab) (h : PacketRun c β A u) :
    let X := front a (1/16)
    let J := 1-squeeze (a.a (foot a 1 (1/16)))
    let s := -2*probeCurl (waterV u (1/16)) (-X)
    HasDerivAt (crossVelocity u) s X ∧ 1/8 ≤ s ∧
    HasDerivWithinAt (spatialVelocity a u) s (Ici X) X ∧
    HasDerivWithinAt (spatialVelocity a u) (s/J) (Iic X) X ∧ s < s/J := by
  obtain ⟨hv,hs⟩ := cross_probe a hβ h
  obtain ⟨hr,hl⟩ := spatial_traces a hv
  have hj := compression_factor a (1/16)
  refine ⟨hv,hs,hr,hl,(lt_div_iff₀ hj.1).mpr ?_⟩
  exact mul_lt_of_lt_one_right (by linarith only [hs]) hj.2

end Kasumi.Echo
end
#print axioms Kasumi.Echo.cross_probe
#print axioms Kasumi.Echo.spatial_traces
#print axioms Kasumi.Echo.dynamic_curl
