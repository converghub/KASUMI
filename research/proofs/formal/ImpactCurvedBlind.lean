import ImpactCurvedFit
import ImpactCurvedVorticity

/-! For one fixed sheet, Mach number and shock speed, any finite family
of probe integrals and point readings admits arbitrary incident curls
on the two sides at the same intersection point. The data include all
five channels, signed work and the full net thermal readings. -/

noncomputable section
namespace Kasumi.Impact.Atlas.Curved
open Coupled MeasureTheory Filter Set
open Crossing (Profile Params Side up down)
open PhaseAffine

variable (H : Sheet) (f g : Profile) (p : Params) (D : ℝ)

def identical (u v : Profile) (φ : Scalar) :=
  Flow.observed (mesh H u v p D) φ = Flow.observed (mesh H f g p D) φ ∧
  Flow.work (mesh H u v p D) (loads p D) φ = Flow.work (mesh H f g p D) (loads p D) φ ∧
  Flow.heats (mesh H u v p D) (loads p D) φ = Flow.heats (mesh H f g p D) (loads p D) φ

theorem identical_of_area {u v : Profile} {φ : Scalar} (hp : Test φ)
    (hl : area (shock D) (fun a => u.u (a 1)) ((side (wall H) (-1)).indicator φ) =
      area (shock D) (fun a => f.u (a 1)) ((side (wall H) (-1)).indicator φ))
    (hr : area (shock D) (fun a => v.u (a 1)) ((side (wall H) 1).indicator φ) =
      area (shock D) (fun a => g.u (a 1)) ((side (wall H) 1).indicator φ)) :
    identical H f g p D u v φ := by
  have h : area (shock D) (sound H u v) φ = area (shock D) (sound H f g) φ := by
    rw [←split_reading H u v D (nice hp.smooth.continuous) hp.cpt,hl,hr,
      split_reading H f g D (nice hp.smooth.continuous) hp.cpt]
  simp only [identical,raw _ _ _ _ _ hp,work_integral _ _ _ _ _ hp,
    heating _ _ _ _ _ hp,h,and_self]

def closeImage (u v : Profile) (ε : ℝ) :=
  ∀ a, |thermalImage H u v p a - thermalImage H f g p a| < ε * thermalImage H f g p a

theorem close_of_profiles {u v : Profile} {ε : ℝ}
    (hl : ∀ y, |u.u y - f.u y| < ε * f.u y)
    (hr : ∀ y, |v.u y - g.u y| < ε * g.u y) :
    closeImage H f g p u v ε := by
  intro a
  rw [thermalImage,thermalImage,←mul_sub,abs_mul,abs_of_pos (coeff_pos p),
    mul_left_comm ε (coeff p)]
  apply mul_lt_mul_of_pos_left _ (coeff_pos p)
  unfold sound
  split
  · exact hl _
  exact hr _

variable {ι : Type} [Fintype ι]

theorem finite_blind (S : Finset ℝ) (φ : ι → Scalar) (hp : ∀ i, Test (φ i))
    (z ωL ωR ε : ℝ) (he : 0 < ε) :
    ∃ u v : Profile,
      (∀ i, identical H f g p D u v (φ i)) ∧
      (∀ y ∈ insert (H.h z) S, u.u y = f.u y ∧ v.u y = g.u y) ∧
      (∀ x, |u.u x - f.u x| < ε * f.u x) ∧
      (∀ x, |v.u x - g.u x| < ε * g.u x) ∧
      closeImage H f g p u v ε ∧
      (∀ s, sheetJump H u v p D s z = sheetJump H f g p D s z) ∧
      ∀ t, Crossing.curlZ (Crossing.branch u p (up p) D) (crossing H D t z) = ωL ∧
        Crossing.curlZ (Crossing.branch v p (up p) D) (crossing H D t z) = ωR := by
  let ψ := fun (b : ℝ) (i : ι) => (side (wall H) b).indicator (φ i)
  have hn (b : ℝ) (i : ι) : Nice (ψ b i) :=
    (nice (hp i).smooth.continuous).restrict (side_open (wall H) b).measurableSet
  have hc (b : ℝ) (i : ι) : HasCompactSupport (ψ b i) := support_indicator (hp i).cpt _
  obtain ⟨u,hu,hbu,huω,hl⟩ :=
    fit f p D S (ψ (-1)) (hn _) (hc _) (H.h z) ωL ε he
  obtain ⟨v,hv,hbv,hvω,hr⟩ :=
    fit g p D S (ψ 1) (hn _) (hc _) (H.h z) ωR ε he
  refine ⟨u,v,fun i => identical_of_area H f g p D (hp i) (hl i) (hr i),
    fun y hy => ⟨hu y hy,hv y hy⟩,hbu,hbv,close_of_profiles H f g p hbu hbv,
    fun s => ?_,fun t => ⟨huω _ rfl,hvω _ rfl⟩⟩
  rw [jump_formula,jump_formula,hu _ (Finset.mem_insert_self _ _),
    hv _ (Finset.mem_insert_self _ _)]

end Kasumi.Impact.Atlas.Curved
#print axioms Kasumi.Impact.Atlas.Curved.identical_of_area
#print axioms Kasumi.Impact.Atlas.Curved.close_of_profiles
#print axioms Kasumi.Impact.Atlas.Curved.finite_blind
