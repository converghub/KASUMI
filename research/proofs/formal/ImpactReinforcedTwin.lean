import ImpactReinforcedRadial
import ImpactReinforcedInvisible

/-! A family of objective elastic materials identical on the
deformation histories of the experiment. Even exact additional first
jets at finitely many arbitrary deformations and a uniform first-jet
tolerance over all matrices allow any higher reinforcement on the
observed deformation window. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Reinforced
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology

open Rail (Rig tilt)
open scoped ContDiff

def Close (S T : Material) (ε : ℝ) :=
  ∀ F, |S.W F - T.W F| + ‖S.P F - T.P F‖ < ε

def baseline (r : Rig) := material r (weight r)

structure Twin (r : Rig) (w : ℝ) (S : Material) : Prop where
  physical : Physical S
  lower : weight r ≤ w
  first : ∀ F, (discrepancy r.d.k).W F = 0 → firstJet S F = firstJet (baseline r) F
  germ : ∀ F, (discrepancy r.d.k).W F = 0 → frobenius.W F < radius r →
    S.W =ᶠ[𝓝 F] (material r w).W

structure Calibrates (r : Rig) (S : Material) (T : Set Mat) (ε : ℝ) : Prop where
  close : Close S (baseline r) ε
  measured : ∀ F ∈ T, firstJet S F = firstJet (baseline r) F
  neighborhoods : ∀ F ∈ T, (discrepancy r.d.k).W F ≠ 0 →
    S.W =ᶠ[𝓝 F] (baseline r).W ∧ S.P =ᶠ[𝓝 F] (baseline r).P

theorem base_twin (r : Rig) : Twin r (weight r) (baseline r) :=
  ⟨material_physical _ le_rfl,le_rfl,fun _ _ => rfl,fun _ _ _ => EventuallyEq.rfl⟩

theorem add_jet (A D : Material) (F : Mat) (h : firstJet D F = (0,0)) :
    firstJet (scaledAdd A D 1) F = firstJet A F := by
  have hw : D.W F = 0 := congrArg Prod.fst h
  have hp : D.P F = 0 := congrArg Prod.snd h
  simp [firstJet,scaledAdd,hw,hp]

theorem distance_add (A D : Material) (hd : Physical D) (F : Mat) :
    |(scaledAdd A D 1).W F - A.W F| + ‖(scaledAdd A D 1).P F - A.P F‖ = jetNorm D F := by
  simp only [scaledAdd,one_smul,one_mul,add_sub_cancel_left,abs_of_nonneg (hd.nonneg F),jetNorm]

theorem material_add (r : Rig) (w : ℝ) (F : Mat) :
    (baseline r).W F + (w - weight r) * (discrepancy r.d.k).W F = (material r w).W F := by
  simp only [baseline,material,discrepancy,Rail.Armour.energy_affine]
  ring

theorem calibrate_gap (r : Rig) {w ε : ℝ} (hw : weight r < w) (hε : 0 < ε)
    {T : Set Mat} (ht : Separated (discrepancy r.d.k) T) :
    ∃ S : Material, Twin r w S ∧ Calibrates r S T ε := by
  let Q := discrepancy r.d.k
  let C := radial (radius r) (w-weight r)
  obtain ⟨D,hd⟩ := invisible (discrepancy_physical r.d.stiffness)
    (radial_physical (radius r) (sub_pos.mpr hw)) (frobenius_compact (radius r+1))
    (radial_off _ _) hε ht
  let A := baseline r
  let S := scaledAdd A D 1
  have ha : Physical A := material_physical r le_rfl
  have hs : Physical S := physical_add ha hd.physical zero_le_one
  refine ⟨S,⟨hs,hw.le,fun F hF => add_jet _ _ _ (hd.fixed F (.inr hF)),?_⟩,
    ⟨?_,fun F hF => add_jet _ _ _ (hd.fixed F (.inl hF)),?_⟩⟩
  · intro F hF hR
    filter_upwards [hd.inner F hF,radial_flat (radius r) (w-weight r) hR] with X hx hC
    change A.W X + 1 * D.W X = _
    change D.W X = C.W X * Q.W X at hx
    change C.W X = w - weight r at hC
    rw [one_mul,hx,hC]
    exact material_add _ _ _
  · intro F
    change |(scaledAdd A D 1).W F - A.W F| + ‖(scaledAdd A D 1).P F - A.P F‖ < ε
    rw [distance_add A D hd.physical]
    exact hd.close F
  intro F hF hn
  have he : S.W =ᶠ[𝓝 F] A.W := by
    filter_upwards [hd.outer F hF hn] with X hx
    change A.W X + 1 * D.W X = A.W X
    rw [hx,mul_zero,add_zero]
  exact ⟨he,piola_germ hs.smooth ha.smooth he⟩


theorem calibrate (r : Rig) {w ε : ℝ} (hw : weight r < w) (hε : 0 < ε)
    {T : Set Mat} (ht : T.Finite) :
    ∃ S : Material, Twin r w S ∧ Calibrates r S T ε :=
  calibrate_gap r hw hε (separated_finite (discrepancy_physical r.d.stiffness) ht)

end Kasumi.Impact.Atlas.Reinforced
#print axioms Kasumi.Impact.Atlas.Reinforced.base_twin
#print axioms Kasumi.Impact.Atlas.Reinforced.add_jet
#print axioms Kasumi.Impact.Atlas.Reinforced.distance_add
#print axioms Kasumi.Impact.Atlas.Reinforced.material_add
#print axioms Kasumi.Impact.Atlas.Reinforced.calibrate_gap
#print axioms Kasumi.Impact.Atlas.Reinforced.calibrate
