import ImpactGermElliptic
import ImpactCrystalResponse

/-! The entire seven-current plane experiment factors through the
constitutive germs. Neither the wave kernel nor the Lax test needs
a caloric continuation between the two observed states. -/
noncomputable section
namespace Kasumi.Impact.Interface.Germ
open Coupled PhaseAffine CrystalStability Filter
open scoped Topology

variable (A : Crystal) {u v : Caloric} {τ s δ d a b : ℝ} {ν : Vec}

theorem pressure_eq (h : Agrees u v τ s) : pressure A v τ s = pressure A u τ s := by
  have he : (fun y => energy A v y s) =ᶠ[𝓝 τ] (fun y => energy A u y s) := by
    filter_upwards [volume_slice h] with y hy
    simp only [energy,hy]
  exact congrArg Neg.neg he.deriv_eq

theorem currents_eq {p : Vec} (h : Agrees u v (stretchN ν p) s) (L : ℝ) (w : Vec) :
    dynamicCurrent A ν v L p w s = dynamicCurrent A ν u L p w s ∧
    totalCurrent A ν v L p w s = totalCurrent A ν u L p w s := by
  have hf : materialForce A ν v p s = materialForce A ν u p s := by
    funext i
    rw [materialForce,materialForce,pressure_eq A h]
  have he : materialEnergy A ν v p s = materialEnergy A ν u p s := by
    rw [materialEnergy,materialEnergy,plane_jac,agrees_value h]
  refine ⟨funext fun i => ?_,?_⟩
  · rw [dynamicCurrent,dynamicCurrent,hf]
  rw [totalCurrent,totalCurrent,hf,mechanical,mechanical,he]

theorem moving_germ (hn : dot ν ν = 1) (h : Agrees u v (1-δ) s)
    (L : ℝ) (w r t : Vec) (c : ℝ) :
    (∀ i, (fun y => dynamicCurrent A ν v L (vectorLine (CrystalStability.offset ν δ) r y)
      (vectorLine w t y) (s+y*c) i) =ᶠ[𝓝 (0:ℝ)] (fun y => dynamicCurrent A ν u L
        (vectorLine (CrystalStability.offset ν δ) r y) (vectorLine w t y) (s+y*c) i)) ∧
    (fun y => totalCurrent A ν v L (vectorLine (CrystalStability.offset ν δ) r y)
      (vectorLine w t y) (s+y*c)) =ᶠ[𝓝 (0:ℝ)] (fun y => totalCurrent A ν u L
        (vectorLine (CrystalStability.offset ν δ) r y) (vectorLine w t y) (s+y*c)) := by
  have hm : ∀ᶠ y in 𝓝 (0:ℝ), Agrees u v (stretchN ν (vectorLine (CrystalStability.offset ν δ) r y)) (s+y*c) :=
    by simp only [normal_line hn]; exact line_germ h _ _
  refine ⟨fun i => ?_,?_⟩
  · filter_upwards [hm] with y hy
    exact congrFun (currents_eq A hy L (vectorLine w t y)).1 i
  filter_upwards [hm] with y hy
  exact (currents_eq A hy L (vectorLine w t y)).2

theorem response_eq (hn : dot ν ν = 1) (h : Agrees u v (1-δ) s) (w : Vec) :
    response A ν w v δ s = response A ν w u δ s := by
  funext x L r t c
  obtain ⟨hd,he⟩ := moving_germ A hn h L ((crystal A ν w δ).v x) r t c
  exact Prod.ext rfl (Prod.ext (funext fun i => (hd i).deriv_eq) he.deriv_eq)

theorem kernel_eq (hn : dot ν ν = 1) (h : Agrees u v (1-δ) s)
    (L : ℝ) (w r t : Vec) (c : ℝ) :
    PlaneKernel A ν v L (CrystalStability.offset ν δ) w s r t c ↔
    PlaneKernel A ν u L (CrystalStability.offset ν δ) w s r t c := by
  obtain ⟨hd,he⟩ := moving_germ A hn h L w r t c
  exact and_congr Iff.rfl (and_congr (forall_congr' fun i => (hd i).hasDerivAt_iff)
    he.hasDerivAt_iff)

theorem speed_eq (hn : dot ν ν = 1) (h : Agrees u v (1-δ) s) (L : ℝ) (w : Vec) :
    PlaneSpeed A ν v L (CrystalStability.offset ν δ) w s ↔ PlaneSpeed A ν u L (CrystalStability.offset ν δ) w s := by
  simp only [PlaneSpeed,kernel_eq A hn h]

theorem jump_eq (hn : dot ν ν = 1) (hl : Agrees u v (1-0) a)
    (hr : Agrees u v (1-d) b) (w : Vec) (L : ℝ) :
    PlaneJump A ν w v d a b L ↔ PlaneJump A ν w u d a b L := by
  have hl' : Agrees u v (stretchN ν (CrystalStability.offset ν 0)) a := by rwa [(offset_zero hn 0).1]
  have hr' : Agrees u v (stretchN ν (CrystalStability.offset ν d)) b := by rwa [(offset_zero hn d).1]
  have h₁ (p : Vec) := (currents_eq A hl' L p).1
  have h₂ (p : Vec) := (currents_eq A hr' L p).1
  have h₃ (p : Vec) := (currents_eq A hl' L p).2
  have h₄ (p : Vec) := (currents_eq A hr' L p).2
  simp only [PlaneJump,h₁,h₂,h₃,h₄]

theorem lax_transfer (hn : dot ν ν = 1) (hl : Agrees u v (1-0) a)
    (hr : Agrees u v (1-d) b) (w : Vec) :
    FirstLax A ν w v d a b ↔ FirstLax A ν w u d a b := by
  simp only [FirstLax,jump_eq A hn hl hr,speed_eq A hn hl,speed_eq A hn hr,kernel_eq A hn hr]

end Kasumi.Impact.Interface.Germ
#print axioms Kasumi.Impact.Interface.Germ.pressure_eq
#print axioms Kasumi.Impact.Interface.Germ.currents_eq
#print axioms Kasumi.Impact.Interface.Germ.moving_germ
#print axioms Kasumi.Impact.Interface.Germ.response_eq
#print axioms Kasumi.Impact.Interface.Germ.kernel_eq
#print axioms Kasumi.Impact.Interface.Germ.speed_eq
#print axioms Kasumi.Impact.Interface.Germ.jump_eq
#print axioms Kasumi.Impact.Interface.Germ.lax_transfer
