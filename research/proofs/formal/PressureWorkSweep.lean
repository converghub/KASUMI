import PressureWorkSharpPeak
import PressureWorkOracle

/-! Uniform maximum of the saved-work error over a storage segment. Pilot certificates can stop at any iteration. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)

variable (k : Mesh V E) (hs : SameLayout g k) (hw : g.w=k.w)
  (u : Vec E) (p : Vec V) (f : Vec E) (z : ℝ → Vec V) (R₂ : ℝ → ℝ)

def exactTrial (b : ℝ) :=
  if h : b ∈ Domain then solution (interpolate g k h) u 0 else 0

def pilot (b : ℝ) (h : b ∈ Domain) (v : Joint V E) :=
  Carries (interpolate g k h) u (z b) v ∧ square (interpolate g k h) v ≤ R₂ b

def exactOracle := oracle g k u p f (exactTrial g k u) (fun _ => 0)

theorem any_gauge {x y : Vec V} (hx : Solves g u x) (hy : Solves g u y) :
    energy g (x-y)=0 := (kernel g _).mpr ((solutions g _ _ _ hy).mp hx)

theorem same_value {x y : Vec V} (hx : Solves g u x) (hy : Solves g u y) :
    value g u x=value g u y := by
  apply sub_eq_zero.mp
  rw [maximizer g u y hx,gap,any_gauge g u hx hy,zero_div]

theorem evaluated {b : ℝ} (hb : b ∈ Domain)
    {q : Vec V} (hq : Solves (interpolate g k hb) u q) :
    workAt g k u p f b = error (interpolate g k hb) u p f q := by
  rw [workAt,dif_pos hb,error,error,same_value _ u (solved _ _ 0) hq]

include hs hw
theorem exact_cuts : Envelope (workAt g k u p f) (exactOracle g k u p f) := by
  apply oracle_ok g k hs hw
  intro b h q hq
  exact (any_gauge _ u (by rw [exactTrial,dif_pos h]; exact solved ..) hq).le

theorem finite_peak (n : ℕ) :
    let o := exactOracle g k u p f
    let b := found o n
    b ∈ Domain ∧ peakLower o n ≤ workAt g k u p f b ∧
      (∀ t ∈ Domain, workAt g k u p f t ≤ peakUpper o n) ∧
      peakUpper o n-peakLower o n ≤ steepest o/2^(n+1) := by
  have he := exact_cuts g k hs hw u p f
  obtain ⟨h₁,h₂,h₃⟩ := peak_band he n
  exact ⟨h₁,h₂,h₃,exact_resolution he (fun _ _ => zero_div _) n⟩

theorem certified_peak
    (hc : ∀ b, ∀ h : b ∈ Domain, ∃ v, pilot g k u z R₂ b h v) (n : ℕ) :
    let o := oracle g k u p f z R₂
    let a := sequence o n
    let b := center a
    (found o n ∈ Domain ∧ peakLower o n ≤ workAt g k u p f (found o n) ∧
      ∀ t ∈ Domain, workAt g k u p f t ≤ peakUpper o n) ∧
    peakUpper o n-peakLower o n ≤ max a.slack ((o b).defect+|(o b).rate|/2^(n+1)) := by
  have he : Envelope (workAt g k u p f) (oracle g k u p f z R₂) := by
    apply oracle_ok g k hs hw
    intro b h q hq
    obtain ⟨v,hv,hc'⟩ := hc b h
    rw [energy_swap]
    exact (error_upper _ hv hq).trans hc'
  exact ⟨peak_band he n,precision he n⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.any_gauge
#print axioms Kasumi.PressureWork.same_value
#print axioms Kasumi.PressureWork.evaluated
#print axioms Kasumi.PressureWork.exact_cuts
#print axioms Kasumi.PressureWork.finite_peak
#print axioms Kasumi.PressureWork.certified_peak
