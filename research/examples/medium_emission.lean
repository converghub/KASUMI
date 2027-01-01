import medium_release

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Deleting shear stiffness alone provides a matched control. -/
def relaxed (b : Body) : Body := { b with rigidity := 0 }

variable (b : Body) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (g : ℝ≥0)

theorem unloaded : stress (shearKernel f hf) (relaxed b) 1 = 0 := by
  have hv := shear_valid _ (simple_profile f hf) (relaxed b).region
  have hw := stress_work _ _ hv 1
  rw [work,shear_work _ _ (simple_profile f hf)] at hw
  simpa [Body.shear,relaxed] using hw

theorem no_motion (t : ℝ) :
    Weak (driven (relaxed b) f hf g) 1 0 t (fun _ => start 1 0) := by
  let S := driven (relaxed b) f hf g
  have hf0 := quiet_force S (fun _ => rfl)
  have hs : stress S.L S.b 1 = 0 := unloaded b f hf
  have h0 : changes S 0 0 = 0 := by
    obtain ⟨hp,hq,hr⟩ := Sweep.no_compression (le_refl 0)
    ext <;> simp [changes,S,driven,Port.loss,Port.shock,Port.rev,Port.input,sensor,
      Sweep.supply,hp,hq,hr]
  have hd : field S (start 1 0) = 0 := by
    simp only [field,start,acceleration,hf0,h0,hs,sub_zero,map_zero]
    rfl
  exact weak_iff.mpr ⟨rfl,fun s _ =>
    ⟨shear_valid _ (simple_profile f hf) _,(hasDerivAt_const s _).congr_deriv hd.symm⟩⟩

def Activated (y : State ℝ) :=
  y.1 < 1 ∧ y.2.1 < 0 ∧ (∀ i, 0 < y.2.2.1 i) ∧ 0 < y.2.2.2.1

theorem rises {t : ℝ} (ht : 0 < t) {y d : ℝ → ℝ} (hz : y 0 = 0)
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt y (d s) s)
    (hp : ∀ s ∈ Ioo 0 t, 0 < d s) : 0 < y t := by
  have hm := strictMonoOn_of_deriv_pos (convex_Icc 0 t) (f:=y)
    (fun s h => (hd s h).continuousAt.continuousWithinAt)
    (fun s h => by
      rw [(hd s (interior_subset h)).deriv]
      rw [interior_Icc] at h
      exact hp s h)
  exact hz ▸ hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht

theorem release (hp : 0 < b.shear {x | deriv f (x 0) ≠ 0}) {x : ℝ → State ℝ}
    (hx : ∀ t, 0 ≤ t → Weak (driven b f hf g) 1 0 t x) :
    ∃ r > (0:ℝ), ∀ t ∈ Ioo 0 r, Activated (x t) := by
  obtain ⟨a,ha,hd⟩ := start_falls b f hf g hp (hx _ le_rfl)
  have hz := (hx _ le_rfl).1
  obtain ⟨r,hr,hh⟩ := below_zero hd (by rw [hz];rfl) ha
  refine ⟨r,hr,fun t ht => ?_⟩
  have hn : ∀ u ∈ Ioo 0 t, (x u).2.1 < 0 :=
    fun u hu => hh u ⟨hu.1,hu.2.trans ht.2⟩
  have he := (hx t ht.1.le).2
  have hq : StrictAntiOn (fun s => (x s).1) (Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 t)
    · exact fun s hs => (he s hs).2.1.continuousAt.continuousWithinAt
    · intro s hs
      rw [(he s (interior_subset hs)).2.1.deriv]
      rw [interior_Icc] at hs
      exact hn s hs
  have hu := hq (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1
  refine ⟨by simpa only [hz,start] using hu,hh t ht,fun i => ?_,?_⟩
  · exact rises ht.1 (y:=fun s => (x s).2.2.1 i)
      (d:=fun s => (changes (driven b f hf g) (x s).2.1 (x s).2.2).1 i)
      (by simp [hz,start]) (fun s hs => hasDerivAt_pi.mp (first_rate (he s hs).2.2.2) i)
      (fun s hs => (hot b f hf g _ (hn s hs) _).1 i)
  · exact rises ht.1 (y:=fun s => (x s).2.2.2.1)
      (d:=fun s => (changes (driven b f hf g) (x s).2.1 (x s).2.2).2.1)
      (by simp [hz,start]) (fun s hs => first_rate (second_rate (he s hs).2.2.2))
      (fun s hs => (hot b f hf g _ (hn s hs) _).2)

open Reaction in
theorem active_shock {y : State ℝ} (hy : Activated y) :
    let r := -y.2.1
    let L := upstream 0 0 0
    let R := downstream 0 0 0 r (neg_pos.mpr hy.2.1).le
    let D := 0 - mach r
    1 < mach r ∧ FrontHeat.Admissible pistonGas normal D L R ∧
    0 < FrontHeat.entropyFlux pistonGas normal D R - FrontHeat.entropyFlux pistonGas normal D L ∧
    FrontHeat.shock pistonGas normal D L R = (sensor 1).shock y.2.1 := by
  have hp := neg_pos.mpr hy.2.1
  obtain ⟨ha,_,hc,_,he⟩ := Sweep.compression_traces 0 0 0 hp
  exact ⟨mach_strict hp,ha,he,hc.trans (sensor_shock _).symm⟩

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.unloaded
#print axioms Kasumi.FreeBoundary.Medium.no_motion
#print axioms Kasumi.FreeBoundary.Medium.rises
#print axioms Kasumi.FreeBoundary.Medium.release
#print axioms Kasumi.FreeBoundary.Medium.active_shock
