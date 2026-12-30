import ImpactOpticsScope

/-! A single all-Mach existence and recovery statement. Motion contains the local and distributional coupled equations, entropy inequalities, elastic law and attached capillary front. The matched numerical comparison has two streams in one open cell and a separate space quadrature. -/
noncomputable section
namespace Kasumi.Impact.Port.Optics
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Coupled Atlas.Cylinder
open Crossing (Profile)
open Atlas.Rail (Rig)
open Atlas.Rim (Arc)

variable {r q : Rig} (f : Profile) {c : Arc} (v : Vec) {p T a b ε B : ℝ} {n m j l : ℕ}

open Design (Grid)
open Filter


open Atlas Atlas.Control

variable {M N γ ρ η : ℝ}

theorem all_mach (c : Arc) (d : Atlas.Rail.Drive) (g : StiffPhase.EOS)
    (hρ : 0 < ρ) (hγ : 1 < γ) (hg : Atlas.Rim.gap c < 1/γ) (hM : 0 ≤ M) (hN : 1 < N)
    (y z ω : ℝ) (S : Finset ℝ) (hη : 0 < η) :
    let R := Atlas.Rail.build d ⟨γ,N,hγ,hN⟩ 0 g hρ
    (∃ (u : ℝ) (w : Vec) (P : Profile), 0 < u ∧ w 1 = y ∧ w 2 = z ∧
      (∀ x ∈ insert (-1/2) S, P.u x = u) ∧ (∀ x, |P.u x-u| < η) ∧
      (∀ i t Z, readings R P c w i t Z M N ω) ∧
      Motion R P c w ∧ positivePressure (flight R P c w) ∧
      (∀ t Z, 0 < t → t < Atlas.Rail.horizon R → |Z| < c.R/2 →
        point (waveFace R P c w t Z) ∈ strip R c w ∧
        Flow.Contacts (traction R P c w) (waveFace R P c w t Z)) ∧
      ∀ T ∈ Ioo (0:ℝ) (Atlas.Rail.horizon R),
        ((∃ Z φ, |Z| < c.R/2 ∧ Detection R P c w T Z φ) ↔ active w) ∧
        ∀ p a b, ∀ hp : 0 < p, Band c a b → Study R P c w hp T a b) ↔
      (M = 0 → y = 0 ∧ z = 0) := by
  intro R
  have h := Atlas.Cylinder.all_mach c d g hρ hγ hM hN y z ω S hη
  constructor
  · rintro ⟨u,w,P,hu,hy,hz,hs,hp,he,hm,_,ha,_⟩
    exact h.mp ⟨u,w,P,hu,hy,hz,hs,hp,he,hm,ha⟩
  intro hv
  obtain ⟨u,w,P,hu,hy,hz,hs,hp,he,hm,ha⟩ := h.mpr hv
  refine ⟨u,w,P,hu,hy,hz,hs,hp,he,hm,hm.pressure.mpr hg,ha,fun T ht => ?_⟩
  have hr : InteriorRun R c T := ⟨rfl,ht.1,ht.2,le_rfl,hg⟩
  exact ⟨(moving_experiment P w hr).2.2.1,fun _ _ _ hp hb => comparison P w hp hr hb⟩

end Kasumi.Impact.Port.Optics
#print axioms Kasumi.Impact.Port.Optics.all_mach
