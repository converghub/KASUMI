import ImpactWindowAggregate

/-! The same reinforced material works for the entire thermal interval and the full viscosity window, for every prescribed incoming laboratory Mach number. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Rail.Window
open Coupled MeasureTheory Set Filter
open scoped Topology

open PhaseAffine Stability
open Crossing (Profile)
open Reinforced (Material Twin experiment twinBody mixedMargin)

variable {r : Rig} {k₀ : ℝ} {S : Material}
variable (f : Profile) (c : Rim.Arc)

open Control Film
open Reinforced (window)

def Unchanged (r : Rig) (f : Profile) (c : Rim.Arc) (S : Material)
    (ws : List Wall) (a b : ℝ) : Prop :=
  let φ := Control.unit (slab a b ws)
  0 < width r φ ∧
  (∀ x, (∃ v : Models r, inspect S v = common r S ∧
    (report r f c S ws a b (Stability.heat v)).front = x) ↔
      x ∈ Ioo (Stability.floor r f φ) (Stability.floor r f φ + width r φ)) ∧
  ∀ d w D α β γ (A : Archive r → ℝ) e R U, 0 ≤ R → 0 ≤ U →
    ((∀ v : Models r, ∀ x y z, CoupledErrors D R U x y z →
      |observe d w (report r f c S ws a b (Stability.heat v)) +
        α*x + β*y + γ*z - A (inspect S v)| ≤ e) ↔
    |Stability.estimate r f c ws a b d w D α - A (common r S)| +
      price d w (width r φ) R U α β γ ≤ e)

theorem unchanged (h : MaterialConditions r k₀ S) {ws : List Wall} {a b : ℝ}
    (s : Rim.Sample r c ws a b) : Unchanged r f c S ws a b :=
  ⟨wide (Rim.sees s),shock_range f c h s,fun d w D α β γ A e _ _ => risk f c h s d w D α β γ A e⟩

def Complete (r : Rig) (S : Material) (k₀ : ℝ) : Prop :=
  (∀ v : Models r, inspect S v = common r S ∧ ∀ p d, Valid r p d S k₀ v) ∧
  (∀ q, (∃ v : Models r, Stability.heat v = q ∧ inspect S v = common r S ∧
    ∀ p d, Valid r p d S k₀ v) ↔ q ∈ Ioo 0 (cap r)) ∧
  ∀ p d ws a b, Rim.Sample r d ws a b → Unchanged r p d S ws a b

theorem complete (h : MaterialConditions r k₀ S) (ht : criticalSlip r ≤ r.d.V) :
    Complete r S k₀ :=
  ⟨fun v => ⟨identical h v,fun p d => valid p d h ht v⟩,
    exact_split h ht,fun p d _ _ _ => unchanged p d h⟩

include c in
theorem all_mach (d : Drive) (g : StiffPhase.EOS) {ρ γ M N : ℝ}
    (hρ : 0 < ρ) (hγ : 1 < γ) (hM : 0 ≤ M) (hN : 1 < N)
    (ω : ℝ) (T : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    let R := build d ⟨γ,N,hγ,hN⟩ (M-N) g hρ
    ∃ p : Profile, (∀ z : X, z 2 = -1/2 → Observable R p z M N ω) ∧
      (∀ y ∈ T, p.u y = 1) ∧ (∀ y, |p.u y - 1| < ε) ∧ PerfectSlip R ∧
      0 < window R ∧ 0 < Reinforced.weight R ∧ 0 < mixedMargin R ∧ 0 < cap R ∧
      (∀ C, Rim.Sample R C (Rim.chamber R C (window R)) 0 (window R)) ∧
      (∀ w ≥ Reinforced.weight R, Complete R (Reinforced.material R w) w) ∧
      ∀ w A, MaterialConditions R w A → Complete R A w := by
  intro R
  obtain ⟨p,ho,_,hp,he,_,hu,hf,_⟩ := Stability.all_mach c d g hρ hγ hM hN ω T hε
  have ht := (Rim.second_law_iff R p c).mp he
  exact ⟨p,ho,hu,hf,hp,Reinforced.window_pos _,Reinforced.weight_pos _,
    Reinforced.mixed_margin_pos _,cap_pos _,fun _ => Reinforced.rim_window,
    fun _ hw => complete (direct hw) ht,fun _ _ h => complete h ht⟩

end Kasumi.Impact.Atlas.Rail.Window
#print axioms Kasumi.Impact.Atlas.Rail.Window.unchanged
#print axioms Kasumi.Impact.Atlas.Rail.Window.complete
#print axioms Kasumi.Impact.Atlas.Rail.Window.all_mach
