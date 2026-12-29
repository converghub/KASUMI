import ThermalRolle
import ThermalRecovery
import ThermalGrid

/-! A fixed graph is chosen before the inverse problem. Every finite
affine sensor of a modal probability vector can be synthesized from one
common, irregularly sampled heat history. -/
noncomputable section
namespace Kasumi.Thermal
open Finset PhaseAffine
open StiffPhase (EOS)

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  {L : I → ℝ} {k : Graph I} {g : Phase I → EOS} {M : ℝ}

def samples (L : I → ℝ) (t : J → ℝ) (j : J) (i : I) := response (L i) (t j)
def table (t : J → ℝ) (j : J) := sample (t j)

theorem instrument {t : K → ℝ} (hL : Function.Injective L)
    (ht : ∀ j, 0 < t j) (hd : Function.Injective t)
    (hn : Fintype.card I ≤ Fintype.card K + 1) (f : I → ℝ) :
    ∃ a b, Reads L (filter t a b) f := by
  obtain ⟨a,b,hb⟩ := synthesis hL ht hd hn f
  exact ⟨a,b,filter_reads (fun j => (ht j).le) hb⟩

theorem identify (hk : Design L k) {t : K → ℝ} (hL : Function.Injective L)
    (ht : ∀ j, 0 < t j) (hd : Function.Injective t)
    (hn : Fintype.card I ≤ Fintype.card K + 1) {f : I → ℝ} {G : Instrument}
    (hG : Reads L G f) (g : Phase I → EOS) (M : ℝ) :
    ∃ a b, Valid g M k (table t) 0 G 0 (fun _ y => a + dot b y) := by
  obtain ⟨a,b,hb⟩ := synthesis hL ht hd hn f
  apply sufficient hk (A:=samples L t) (fun j => sample_reads L (ht j).le) hG
  exact ⟨a,b,fun i => by simp [hb,dot,samples]⟩

/-- Choose the rates, the graph, and one calibration schedule. For every
finite matrix and target, construct affine heat filters with exactly the
same minimax problem, including against predictors using all side data. -/
theorem universal [Nonempty I] (L : I → ℝ) (hp : ∀ i, 0 < L i)
    (hL : Function.Injective L) {t : K → ℝ} (ht : ∀ j, 0 < t j)
    (hd : Function.Injective t) (hn : Fintype.card I ≤ Fintype.card K + 1) :
    ∃ k, Design L k ∧ ∀ {B : Type*} [Fintype B] (A : B → I → ℝ) (f : I → ℝ),
      ∃ (a : B → ℝ) (b : B → K → ℝ) (d : ℝ) (w : K → ℝ),
      let F := fun j => filter t (a j) (b j)
      let G := filter t d w
      (∀ j, Reads L (F j) (A j)) ∧ Reads L G f ∧
      ∀ (g : Phase I → EOS) (M : ℝ), (∀ i, (g i).cv = 1) → 0 ≤ M →
      ∀ (ε : B → ℝ), (∀ j, 0 ≤ ε j) → ∀ r, 0 ≤ r →
        ((∃ R, Valid g M k F ε G r R) ↔ Dual A ε f r) := by
  obtain ⟨k,hk⟩ := design L hp
  refine ⟨k,hk,?_⟩
  intro B _ A f
  choose a b hF using fun j => instrument hL ht hd hn (A j)
  obtain ⟨d,w,hG⟩ := instrument hL ht hd hn f
  exact ⟨a,b,d,w,hF,hG,fun g M hc hM ε he r hr => exact_risk hk hc hM hF hG he hr⟩

theorem calendar [Nonempty I] (hk : Design L k) (hc : ∀ i, (g i).cv = 1)
    (hM : 0 ≤ M) {t ε : J → ℝ} (ht : ∀ j, 0 ≤ t j) (he : ∀ j, 0 ≤ ε j)
    {T : ℝ} (hT : 0 ≤ T) {r : ℝ} (hr : 0 ≤ r) :
    (∃ R, Valid g M k (table t) ε (sample T) r R) ↔
      PairBound (samples L t) ε (fun i => response (L i) T) r := by
  rw [duality _ _ _ _ he hr]
  exact exact_risk hk hc hM (fun j => sample_reads L (ht j)) (sample_reads L hT) he hr

theorem closed_form (m : ℕ) {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    ∃ k, Design (Grid.rates m a h) k ∧
      ∀ (g : Phase (Fin (m+2)) → EOS) (M : ℝ), (∀ i, (g i).cv = 1) → 0 ≤ M →
      ∀ t : Fin m → ℝ, (∀ j, 0 < t j) → Function.Injective t →
      ∀ T r : ℝ, 0 ≤ T → 0 ≤ r →
        ((∃ R, Valid g M k (table t) 0 (sample T) r R) ↔ Grid.radius a h t T ≤ r) := by
  obtain ⟨k,hk⟩ := design (Grid.rates m a h) (fun i => by unfold Grid.rates; positivity)
  refine ⟨k,hk,fun g M hc hM t ht hd T r hT hr => ?_⟩
  exact (calendar hk hc hM (fun j => (ht j).le) (fun _ => le_rfl) hT hr).trans
    (Grid.sharp ha hh ht hd hT r)

end Kasumi.Thermal
#print axioms Kasumi.Thermal.instrument
#print axioms Kasumi.Thermal.identify
#print axioms Kasumi.Thermal.universal
#print axioms Kasumi.Thermal.calendar
#print axioms Kasumi.Thermal.closed_form
