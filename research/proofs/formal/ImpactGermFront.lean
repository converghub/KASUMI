import ImpactGermTune

/-! Germ equality simultaneously fixes the two-variable Taylor data
of every order and transfers all state and solid front conditions. -/
noncomputable section
namespace Kasumi.Impact.Interface.Germ
open Coupled PhaseAffine Filter Set
open scoped Topology

variable {u v : Caloric} {τ s : ℝ} {l r : Body} {x : X} {ν : Vec} {D a b g : ℝ}

theorem jet (h : Agrees u v τ s) (n : ℕ) :
    iteratedFDeriv ℝ n (fun p : ℝ × ℝ => v.U p.1 p.2) (τ,s) =
    iteratedFDeriv ℝ n (fun p : ℝ × ℝ => u.U p.1 p.2) (τ,s) := by
  unfold Agrees at h
  have hs := h.filter_mono (nhdsWithin_le_nhds (s := univ))
  simpa only [iteratedFDerivWithin_univ] using
    hs.iteratedFDerivWithin_eq (𝕜 := ℝ) h.eq_of_nhds n

theorem all_jets (h : Agrees u v τ s) :
    ∀ᶠ p in 𝓝 (τ,s), ∀ n,
      iteratedFDeriv ℝ n (fun y : ℝ × ℝ => v.U y.1 y.2) p =
      iteratedFDeriv ℝ n (fun y : ℝ × ℝ => u.U y.1 y.2) p := by
  have hh : ∀ᶠ p in 𝓝 (τ,s), Agrees u v p.1 p.2 := eventually_eventually_nhds.mpr h
  filter_upwards [hh] with p hp
  exact jet hp

theorem entropy_slice (h : Agrees u v τ s) : v.U τ =ᶠ[𝓝 s] u.U τ := by
  unfold Agrees at h
  have hc : ContinuousAt (fun y : ℝ => (τ,y)) s := continuousAt_const.prodMk continuousAt_id
  exact h.comp_tendsto hc

theorem volume_slice (h : Agrees u v τ s) :
    (fun y => v.U y s) =ᶠ[𝓝 τ] (fun y => u.U y s) := by
  unfold Agrees at h
  have hc : ContinuousAt (fun y : ℝ => (y,s)) τ := continuousAt_id.prodMk continuousAt_const
  exact h.comp_tendsto hc

theorem transfer_state (h : SolidState l x ν u s) (he : Agrees u v (volume l x) s) :
    SolidState l x ν v s :=
  ⟨h.solid,h.density,h.orientation,h.temperature,h.energy.trans (agrees_value he).symm,
   h.thermal.congr_of_eventuallyEq (entropy_slice he),
   h.pressure.congr_of_eventuallyEq (volume_slice he),h.adiabatic,h.inviscid⟩

theorem transfer_front (h : SolidFront l r x ν D u a b)
    (hl : Agrees u v (volume l x) a) (hr : Agrees u v (volume r x) b) :
    SolidFront l r x ν D v a b :=
  ⟨transfer_state h.left hl,transfer_state h.right hr,h.potential,h.commonW,h.commonP,
    h.massReference,h.direction,h.crossing,h.mass,h.hadamard,h.impulse,h.hugoniot,h.entropy⟩

structure Alternative (l r : Body) (x : X) (ν : Vec) (D : ℝ) (u v : Caloric)
    (a b : ℝ) : Prop where
  left : Agrees u v (volume l x) a
  right : Agrees u v (volume r x) b
  front : SolidFront l r x ν D v a b

theorem forward (h : SolidFront l r x ν D u a b) (hm : 0 < rate l x ν D)
    (ht : Tuned u v (volume l x) (volume r x) a b g) :
    Alternative l r x ν D u v a b ∧ heating l r x ν D v a b = rate l x ν D * g := by
  refine ⟨⟨ht.upstream a,ht.downstream,transfer_front h (ht.upstream a) ht.downstream⟩,?_⟩
  unfold heating
  simp only [if_pos hm.le,tuned_gain ht]

theorem backward (h : SolidFront l r x ν D u a b) (hm : rate l x ν D < 0)
    (ht : Tuned u v (volume r x) (volume l x) b a g) :
    Alternative l r x ν D u v a b ∧ heating l r x ν D v a b = -rate l x ν D * g := by
  refine ⟨⟨ht.downstream,ht.upstream b,transfer_front h ht.downstream (ht.upstream b)⟩,?_⟩
  unfold heating
  rw [if_neg hm.not_le,←tuned_gain ht]
  ring

theorem split (h : Alternative l r x ν D u v a b) :
    isentropic l r x ν D v a b =
      normal (thermal r) x ν D - normal (thermal l) x ν D - heating l r x ν D v a b :=
  eq_sub_of_add_eq (solid_thermal h.front).symm

end Kasumi.Impact.Interface.Germ
#print axioms Kasumi.Impact.Interface.Germ.jet
#print axioms Kasumi.Impact.Interface.Germ.all_jets
#print axioms Kasumi.Impact.Interface.Germ.entropy_slice
#print axioms Kasumi.Impact.Interface.Germ.volume_slice
#print axioms Kasumi.Impact.Interface.Germ.transfer_state
#print axioms Kasumi.Impact.Interface.Germ.transfer_front
#print axioms Kasumi.Impact.Interface.Germ.forward
#print axioms Kasumi.Impact.Interface.Germ.backward
#print axioms Kasumi.Impact.Interface.Germ.split
