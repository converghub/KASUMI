import ImpactCrystalAcoustic

/-! The material currents coincide with actual normal momentum and total
energy currents on both constant traces. The remaining three identities
are the kinematic jumps of the same material deformation. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine

def PlaneJump (A : Crystal) (ν v : Vec) (u : Caloric) (d a b L : ℝ) : Prop :=
  ∀ x,
    let l := (crystal A ν v 0).v x
    let r := (crystal A ν v d).v x
    (∀ i, kinematicCurrent L (offset ν d) r i = kinematicCurrent L (offset ν 0) l i) ∧
    (∀ i, dynamicCurrent A ν u L (offset ν d) r b i =
      dynamicCurrent A ν u L (offset ν 0) l a i) ∧
    totalCurrent A ν u L (offset ν d) r b = totalCurrent A ν u L (offset ν 0) l a

variable (A : Crystal) {ν : Vec} (v : Vec) {d δ : ℝ}

theorem material_state_projection (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1)
    (z : ℝ) (hδ : δ = 0 ∨ δ = d) (x : X) :
    let B := crystal A ν v δ
    let u := modified A d z
    let s := entropyAt A d z δ
    B.F x = plane ν (offset ν δ) ∧
    force B x ν = materialForce A ν u (offset ν δ) s ∧
    mechanical A ν u (offset ν δ) (B.v x) s = B.e x + B.W (B.F x) + kinetic B x := by
  have h := modified_state A v hn hd hu z hδ x
  have ht : δ < 1 := by rcases hδ with rfl|rfl <;> linarith
  have hj : jac (plane ν (offset ν δ)) = volume (crystal A ν v δ) x := by
    rw [offset_plane,squeeze_jac hn,volume_crystal]
  refine ⟨by rw [offset_plane]; rfl,?_,?_⟩
  · funext i
    rw [solid_force h,crystal_reference A v hn ht,plane_traction _ A hn,hj,
      show deriv (fun t => (modified A d z).U t (entropyAt A d z δ))
        (volume (crystal A ν v δ) x) = -(crystal A ν v δ).p x from h.pressure.deriv,
      offset_plane,neg_mul,←sub_eq_add_neg]
    rfl
  rw [mechanical,materialEnergy,hj,h.energy,offset_plane]
  simp only [crystal,homogeneous,kinetic,dot,sq,entropyAt]
  ring

theorem current_projection (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1)
    (z : ℝ) (hδ : δ = 0 ∨ δ = d) (x : X) :
    let B := crystal A ν v δ
    let u := modified A d z
    let s := entropyAt A d z δ
    let D := speed A ν v d
    let L := -impedance A d
    (∀ i, dynamicCurrent A ν u L (offset ν δ) (B.v x) s i = normal (momentum B i) x ν D) ∧
    totalCurrent A ν u L (offset ν δ) (B.v x) s = normal (total B) x ν D := by
  obtain ⟨_,hf,he⟩ := material_state_projection A v hn hd hu z hδ x
  have hm : rate (crystal A ν v δ) x ν (speed A ν v d) = impedance A d := by
    rcases hδ with rfl|rfl
    · exact upstream_rate A v d x
    exact downstream_rate A v hn hu x
  have hq := (modified_state A v hn hd hu z hδ x).adiabatic
  refine ⟨fun i => ?_,?_⟩
  · rw [dynamicCurrent,normal_momentum,hm,hf]
    ring
  rw [totalCurrent,normal_total,hf,he,hm,hq]
  ring

theorem plane_jump (hn : dot ν ν = 1) (hd : 0 < d) (hu : d < 1) (z : ℝ) :
    PlaneJump A ν v (modified A d z) d (specificEntropy A 0) (specificEntropy A d - z)
      (-impedance A d) := by
  intro x
  obtain ⟨_,hp,he,_⟩ := load_free hn (crystal_law A v hn hd hu x)
  obtain ⟨pl,el⟩ := current_projection A v hn hd hu z (Or.inl rfl) x
  obtain ⟨pr,er⟩ := current_projection A v hn hd hu z (Or.inr rfl) x
  rw [←(entropy_ends A hd z).1,←(entropy_ends A hd z).2]
  refine ⟨fun i => ?_,fun i => (pr i).trans ((hp i).trans (pl i).symm),er.trans (he.trans el.symm)⟩
  simp only [kinematicCurrent,offset,crystal,homogeneous]
  ring

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.material_state_projection
#print axioms Kasumi.Impact.CrystalStability.current_projection
#print axioms Kasumi.Impact.CrystalStability.plane_jump
