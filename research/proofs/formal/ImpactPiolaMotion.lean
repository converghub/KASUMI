import ImpactPiolaRegion

/-! Away from the wave, the deformation is the derivative of the
unique material trajectory map and the assembled Eulerian currents
are differentiable. The strong equations below differentiate those
assembled currents. The integral laws also account for the wave. -/
noncomputable section
namespace Kasumi.Impact.Piola
open Coupled Wedge Film MeasureTheory Filter
open scoped Topology

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool) {z : X}

def RegularSite (z : X) :=
  w.inside z ∧ S.material z = .solid ∧ z 1 ≠ Solution.front S (z 0)

def ClassicalLaw (C : Current) (z : X) :=
  (∀ k, DifferentiableAt ℝ (C k) z) ∧ divergence C z = 0

def Kinematics (z : X) :=
  let B := Solution.field d w b i z
  0 < jac (B.F z) ∧ B.ρ z * jac (B.F z) = S.solid.ρ ∧
    ∃! Y : Vec, S.depth < Y 0 ∧ Solution.motion d S (z 0) Y = Solution.position b z ∧
      HasDerivAt (fun t => Solution.motion d S t Y) (B.v z) (z 0) ∧
      ∃ L : Vec →L[ℝ] Vec, HasFDerivAt (Solution.motion d S (z 0)) L Y ∧
        ∀ j k, L (Pi.single k 1) j = B.F z j k

theorem regular_ae : ∀ᵐ z ∂volume.restrict (solidRegion w), RegularSite w z := by
  have hm : MeasurableSet (solidRegion w) :=
    (show MeasurableSet w.box by rw [w.box_eq]; exact measurableSet_Icc).inter
      (Second.material_measurable S .solid)
  have hi := ae_restrict_of_ae_restrict_of_subset
    (show solidRegion w ⊆ w.box from Set.inter_subset_left) (box_interior w)
  have hn := measure_zero_iff_ae_nmem.mp (Partition.thin w.start w.finish (waveLine S))
  filter_upwards [ae_restrict_mem hm,hi,ae_restrict_of_ae hn] with p hp hu hf
  refine ⟨hu,hp.2,fun he => hf ⟨hp.1.1,?_,hp.1.2.2⟩⟩
  have eq : p 1 = pos (waveLine S) (p 0) := by rw [waveLine,path_pos]; exact he
  exact ⟨eq.ge,eq.le⟩

theorem local_selection (hz : RegularSite w z) :
    ∀ᶠ p in 𝓝 z, S.material p = .solid ∧
      Solution.field d w b i p = Solution.field d w b i z := by
  obtain ⟨hi,hs,hf⟩ := hz
  have hw : Continuous (fun p : X => Solution.wall S (p 0)) := by
    unfold Solution.wall
    fun_prop
  have hc : Continuous (fun p : X => Solution.front S (p 0)) := by
    unfold Solution.front
    fun_prop
  have h₁ : ∀ᶠ p in 𝓝 z, Solution.wall S (p 0) < p 1 :=
    (isOpen_lt hw (continuous_apply 1)).mem_nhds ((Solution.right_solid z S).mp hs)
  have h₂ : ∀ᶠ p in 𝓝 z, (p 1 ≤ Solution.front S (p 0)) ↔ (z 1 ≤ Solution.front S (z 0)) := by
    rcases lt_or_gt_of_ne hf with h|h
    · have hk : ∀ᶠ p in 𝓝 z, p 1 < Solution.front S (p 0) :=
        (isOpen_lt (continuous_apply 1) hc).mem_nhds h
      exact hk.mono fun _ hp => iff_of_true hp.le h.le
    have hk : ∀ᶠ p in 𝓝 z, Solution.front S (p 0) < p 1 :=
      (isOpen_lt hc (continuous_apply 1)).mem_nhds h
    exact hk.mono fun _ hp => iff_of_false (not_le.mpr hp) (not_le.mpr h)
  have h₃ := w.probe_smooth.continuous.continuousAt.eventually
    (eventually_gt_nhds ((w.probe_pos z).mpr hi))
  filter_upwards [h₁,h₂,h₃] with p hsol hside hp
  have hp' := (Solution.right_solid p S).mpr hsol
  refine ⟨hp',?_⟩
  rw [Solution.body d w b i p (Release.Second.inside_box w ((w.probe_pos p).mp hp)) hp',
    Solution.body d w b i z (Release.Second.inside_box w hi) hs]
  simp only [hside]

theorem extension_classical (P : Body → Current) (hz : RegularSite w z)
    (hc : Free (P (Solution.field d w b i z))) :
    ClassicalLaw (zeroExtend d w b i P) z := by
  have he (k : Slot) : zeroExtend d w b i P k =ᶠ[𝓝 z] P (Solution.field d w b i z) k := by
    filter_upwards [local_selection d w b i hz] with p hp
    rw [zeroExtend,if_pos hp.1,hp.2]
  refine ⟨fun k => (he k).differentiableAt_iff.mpr ((hc.smooth k).differentiable le_rfl z),?_⟩
  apply Eq.trans _ (hc.div z)
  exact Finset.sum_congr rfl fun k _ => by unfold dx; rw [(he k).fderiv_eq]

variable (h : S.Oriented)
include h

theorem material_derivative (hz : RegularSite w z) : Kinematics d w b i z := by
  have hb := Release.Second.inside_box w hz.1
  have hv : (if z 1 ≤ Solution.front S (z 0) then S.speed else 0) < S.solid.c := by
    split
    · exact h
    exact S.solid.speed
  have hm := plate_mass d S.solid hv b z
  rw [←Solution.body d w b i z hb hz.2.1] at hm
  exact ⟨hm.1,hm.2,Solution.deformation d w b i z h hb hz.2.1 hz.2.2⟩

theorem actual_classical (hz : RegularSite w z) (A : Axis) :
    ClassicalLaw (solidColumn d w b i A) z ∧
      ∀ j, ClassicalLaw (solidEvolution d w b i j A) z := by
  have hb := Solution.body d w b i z (Release.Second.inside_box w hz.1) hz.2.1
  constructor
  · apply extension_classical d w b i (fun B => column B A) hz
    rw [hb]
    split
    · exact (column_transmission d b h A).moving
    exact (column_transmission d b h A).rest
  intro j
  apply extension_classical d w b i (fun B => evolution B j A) hz
  rw [hb]
  split
  · exact (evolution_transmission d b h j A).moving
  exact (evolution_transmission d b h j A).rest

theorem actual_ae :
    ∀ᵐ z ∂volume.restrict (solidRegion w), Kinematics d w b i z ∧
      ∀ A, ClassicalLaw (solidColumn d w b i A) z ∧
        ∀ j, ClassicalLaw (solidEvolution d w b i j A) z :=
  (regular_ae w).mono fun _ hz =>
    ⟨material_derivative d w b i h hz,actual_classical d w b i h hz⟩

end Kasumi.Impact.Piola
#print axioms Kasumi.Impact.Piola.regular_ae
#print axioms Kasumi.Impact.Piola.local_selection
#print axioms Kasumi.Impact.Piola.extension_classical
#print axioms Kasumi.Impact.Piola.material_derivative
#print axioms Kasumi.Impact.Piola.actual_classical
#print axioms Kasumi.Impact.Piola.actual_ae
