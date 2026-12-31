import ImpactFluxDecision

/-! Report with prescribed shock-relative normal Mach. The check covers the reconstructed physical state as well as the displayed heat and dimensionless correction. -/
namespace Kasumi.Impact.CubicFlux.Certificate
open Set


structure Fixed where
  N : ℚ
  w : ℚ
  r : ℚ
  d : ℚ
  P : ℚ
  cL : ℚ
  cU : ℚ
  hL : ℚ
  hU : ℚ
  n : ℕ
  exact : Bool
  offer : Test

def setting (f : Fixed) (s : Source) : Bool :=
  let z := parameter s * f.w
  decide (1 < f.N ∧ 0 < f.w ∧ f.w < 1 ∧
    f.w = 1-1/f.N^2 ∧ f.r = 1/(1-z) ∧ f.d = s.ρ*s.u^2/z ∧
    f.P = f.d*(1-f.w)/(s.g*z) ∧ f.exact = decide (s.g = 2))

def reliable (f : Fixed) (s : Source) : Bool :=
  let p := lo (parameter s) f.w f.n
  let q := hi (parameter s) f.w f.n
  decide (0 ≤ score p f.cL ∧ score q f.cU ≤ 0 ∧
          0 ≤ score p (f.hL/s.B) ∧ score q (f.hU/s.B) ≤ 0)

def physicalState (f : Fixed) (p : Fluid × ℝ) :=
  strength (mach p) = f.w ∧ p.1.r p.2 = f.r ∧ p.2 = f.d ∧ p.1.P = f.P

def result (f : Fixed) (s : Source) (p : Fluid × ℝ) :=
  correction p.1 p.2 ∈ Icc (f.cL:ℝ) f.cU ∧ p.1.heat p.2 ∈ Icc (f.hL:ℝ) f.hU ∧
  (f.exact → correction p.1 p.2 = f.r) ∧
  means s f.w f.n (p.1.heat p.2) f.offer

variable {f : Fixed} {s : Source} {a : Fluid}

theorem state_correct (h : setting f s) (ha : agrees s a) {p : Fluid × ℝ}
    (hp : data a s.u p) (hm : mach p = f.N) : physicalState f p := by
  rcases p with ⟨b,d⟩
  simp only [setting,decide_eq_true_eq] at h
  obtain ⟨_,_,_,hw,hr,hd,hP,_⟩ := h
  have he : strength (mach (b,d)) = f.w := by
    rw [hm,hw,strength]
    push_cast
    rfl
  have hj : d = f.d := by
    rw [pressure_rise a hp hm,← hm,he,ha.2,← cast_parameter ha,hd]
    push_cast
    rfl
  refine ⟨he,?_,hj,?_⟩
  · change b.r d = (f.r:ℝ)
    rw [known_ratio a hp,he,← cast_parameter ha,hr,ratio]
    push_cast
    rw [one_div]
  change b.P = (f.P:ℝ)
  rw [upstream a hp hm,← hm,he,← cast_parameter ha,ha.1,hP,hj]
  push_cast
  rfl

end Kasumi.Impact.CubicFlux.Certificate
#print axioms Kasumi.Impact.CubicFlux.Certificate.state_correct
