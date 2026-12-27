import AllMach

/-! Pointwise reduction in arbitrary finite dimension. The surface
normal and its normal speed may change from point to point. The
statement uses just the traces at the event. -/
noncomputable section
namespace Kasumi.NormalTrace
open Jump Real Finset

structure State (ι : Type*) where
  ρ : ℝ
  p : ℝ
  v : ι → ℝ
  density : 0 < ρ
  pressure : 0 < p

variable {ι : Type*} [Fintype ι] (ν : ι → ℝ)
def u (a : State ι) := ∑ i, ν i * a.v i
def tang (a : State ι) (i : ι) := a.v i - u ν a * ν i
def energy (γ : ℝ) (a : State ι) := a.p/(γ-1) + a.ρ*(∑ i, a.v i ^2)/2
def j (D : ℝ) (a : State ι) := a.ρ*(u ν a - D)

def localState (a : State ι) : Gas :=
  ⟨a.ρ,a.p,u ν a,√(∑ i, (tang ν a i)^2),a.density,a.pressure⟩

structure Conservation (γ D : ℝ) (a b : State ι) : Prop where
  mass : j ν D a = j ν D b
  momentum : ∀ i, j ν D a*a.v i + a.p*ν i = j ν D b*b.v i + b.p*ν i
  energyFlux : (u ν a-D)*energy γ a + a.p*u ν a =
    (u ν b-D)*energy γ b + b.p*u ν b

variable {a b : State ι} {γ D : ℝ}

theorem pythagoras (hn : ∑ i, ν i^2 = 1) (a : State ι) :
    (u ν a)^2 + (∑ i, tang ν a i ^2) = ∑ i, a.v i ^2 := by
  have h : (∑ i, tang ν a i ^2) = (∑ i, a.v i ^2) -
      (2*u ν a)*(∑ i, ν i*a.v i) + (u ν a)^2*(∑ i, ν i^2) := by
    rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold tang
    ring
  rw [h,hn]
  unfold u
  ring

theorem preserves (hn : ∑ i, ν i^2 = 1) (a : State ι) (γ : ℝ) :
    (localState ν a).E γ = energy γ a := by
  simp only [localState,Gas.E,energy,sq_sqrt (sum_nonneg (fun i _ => sq_nonneg (tang ν a i))),
    pythagoras ν hn a]

theorem normal (hn : ∑ i, ν i^2 = 1) (h : Conservation ν γ D a b) :
    j ν D a*u ν a + a.p = j ν D b*u ν b + b.p := by
  have hd (c : State ι) : (∑ i, ν i*(j ν D c*c.v i + c.p*ν i)) =
      j ν D c*u ν c + c.p := by
    calc
      _ = j ν D c*(∑ i, ν i*c.v i) + c.p*(∑ i, ν i^2) := by
        rw [mul_sum,mul_sum,←sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        ring
      _ = _ := by rw [hn,mul_one];rfl
  rw [←hd a,←hd b]
  exact sum_congr rfl fun i _ => by rw [h.momentum i]

theorem reduce (hn : ∑ i, ν i^2 = 1) (h : Conservation ν γ D a b) (hp : a.p < b.p) :
    tang ν a = tang ν b ∧ RH γ D (localState ν a) (localState ν b) := by
  have hs := normal ν hn h
  have hj : j ν D a ≠ 0 := by
    intro hz
    rw [← h.mass,hz,zero_mul,zero_mul,zero_add,zero_add] at hs
    exact hp.ne hs
  have he : tang ν a = tang ν b := by
    funext i
    have hi := h.momentum i
    rw [←h.mass] at hs hi
    apply mul_left_cancel₀ hj
    unfold tang
    linarith only [hi,congrArg (fun z => z*ν i) hs]
  refine ⟨he,h.mass,hs,?_,?_⟩
  · change j ν D a * √(∑ i, (tang ν a i)^2) = j ν D b * √(∑ i, (tang ν b i)^2)
    rw [he,h.mass]
  rw [Gas.work,Gas.work,preserves ν hn,preserves ν hn]
  exact h.energyFlux

theorem distinguish (hg : 1 < γ) (hn : ∑ i, ν i^2 = 1)
    (h : Conservation ν γ D a b) (hp : a.p < b.p) (n : State ι) :
    1 < a.ρ * (u ν a - D)^2/(γ*a.p) ∧
    AllMach.Classified γ D (localState ν a) (localState ν b) (localState ν n) := by
  have hh := (reduce ν hn h hp).2
  exact ⟨(Physics.strength hg hh hp).1,AllMach.classify hg hh hp _⟩

end Kasumi.NormalTrace
#print axioms Kasumi.NormalTrace.pythagoras
#print axioms Kasumi.NormalTrace.preserves
#print axioms Kasumi.NormalTrace.normal
#print axioms Kasumi.NormalTrace.reduce
#print axioms Kasumi.NormalTrace.distinguish
