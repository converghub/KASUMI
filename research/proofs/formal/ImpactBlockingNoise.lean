import ImpactBlockingStates
import ImpactBlockingTransfer

/-! Arbitrary additive price uncertainty, including biased, unbounded or
lower-dimensional sets. The observation is the sum of the physical prices and
an unknown vector in N. The chart is always screened at the physical prices. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking.Robust
open Quadratic Set
open scoped Pointwise

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {N : Set Quote} {B d : ℝ} {g : Quote → ℝ}

def Noisy (t τ σ p q : ℝ) (A : ι → Reading) (N : Set Quote) (g : Quote → ℝ) (B : ℝ) :=
  ∀ F, screened t (pair τ σ) p q F → Reads A F → ∀ z ∈ N,
    |F (pair τ σ) - g (observe F (pair τ σ)+z)| ≤ B

def NoisyHeat (t p q : ℝ) (A : ι → Reading) (l j : ι)
    (N : Set Quote) (g : Quote → ℝ) (B : ℝ) :=
  ∀ F, screened t (target A l j) p q F → Reads A F → ∀ z ∈ N,
    |dissipation A l j F - g (observe F (target A l j)+z)| ≤ B

def costOf (t τ σ p q : ℝ) (A : ι → Reading) (N : Set Quote) : ℝ :=
  radius (reportSet (states t τ σ p q A) N)

theorem noisy_sub {κ : Type*} (f : κ → ι) (h : Noisy t τ σ p q (A ∘ f) N g B) :
    Noisy t τ σ p q A N g B := fun F hF hr => h F hF (subreads f hr)

theorem heat_iff (l j : ι) : NoisyHeat t p q A l j N g B ↔
    Noisy t (A j).τ (A l).s p q A N (fun s => (A j).U - g s) B := by
  constructor
  · intro h F hF hr z hz
    have he := h F hF hr z hz
    rw [dissipation,(hr j).1,target,abs_le] at he
    dsimp only
    exact abs_le.mpr ⟨by linarith only [he.2], by linarith only [he.1]⟩
  intro h F hF hr z hz
  have he := abs_le.mp (h F hF hr z hz)
  rw [dissipation,(hr j).1,target,abs_le]
  dsimp only at he
  exact ⟨by linarith only [he.2], by linarith only [he.1]⟩

variable [Finite ι]

theorem noisy_iff (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : pair τ σ ∉ range (site ∘ A)) (h : Possible t τ σ p q A) :
    Noisy t τ σ p q A N g B ↔ Error (reportSet (states t τ σ p q A) N) g B := by
  constructor
  · rintro he ⟨u,r⟩ hs
    obtain ⟨s,h1,z,hz,rfl⟩ := in_report.mp hs
    obtain ⟨F,hF,hr⟩ := h
    obtain ⟨G,hG,hg,hu,h2⟩ := prescribe ht hp hq hF.1 hr h1
    have he' := he G hG (reads_fits hr hg) z hz
    rwa [hu,h2] at he'
  exact fun he F hF hr z hz => he (_,_) (in_report.mpr
    ⟨_,observed_rows ht hn hF hr,z,hz,rfl⟩)

theorem same_reports (ht : 0 < t) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hn : pair τ σ ∉ range (site ∘ A)) {F : Plane → ℝ} (hF : BoundedLaw t F)
    (hr : Reads A F) :
    d ∈ chords (reportSet (states t τ σ p q A) N) ↔
    ∃ G H, screened t (pair τ σ) p q G ∧ screened t (pair τ σ) p q H ∧
      Fits F G (range (site ∘ A)) ∧ Fits F H (range (site ∘ A)) ∧
      (∃ z ∈ N, ∃ w ∈ N, observe G (pair τ σ)+z = observe H (pair τ σ)+w) ∧
      H (pair τ σ) - G (pair τ σ) = d := by
  rw [chord_iff]
  constructor
  · rintro ⟨u,r,hu,hv⟩
    obtain ⟨x,hx,z,hz,h1⟩ := in_report.mp hu
    obtain ⟨y,hy,w,hw,h2⟩ := in_report.mp hv
    obtain ⟨G,hG,hg,h3,h4⟩ := prescribe ht hp hq hF hr hx
    obtain ⟨H,hH,hh,h5,h6⟩ := prescribe ht hp hq hF hr hy
    refine ⟨G,H,hG,hH,hg,hh,⟨z,hz,w,hw,?_⟩,?_⟩
    · rw [h4,h6,h1,h2]
    rw [h3,h5,add_sub_cancel_left]
  rintro ⟨G,H,hG,hH,hg,hh,⟨z,hz,w,hw,he⟩,rfl⟩
  refine ⟨_,_,in_report.mpr ⟨_,observed_rows ht hn hG (reads_fits hr hg),z,hz,rfl⟩,?_⟩
  rw [add_sub_cancel]
  exact in_report.mpr ⟨_,observed_rows ht hn hH (reads_fits hr hh),w,hw,he.symm⟩

end Kasumi.Impact.Envelope.Blocking.Robust
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.noisy_sub
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.heat_iff
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.noisy_iff
#print axioms Kasumi.Impact.Envelope.Blocking.Robust.same_reports
