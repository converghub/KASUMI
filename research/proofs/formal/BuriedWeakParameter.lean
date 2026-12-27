import BuriedWeakTrain

/-! Parameters remain continuous after integration over fixed or continuously moving compact intervals. -/
noncomputable section
namespace Kasumi.BuriedWeak
open Set
open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    {a b : ℝ} {f : X → ℝ → ℝ}

theorem parameter_forward (hf : Continuous (Function.uncurry f)) (h : a ≤ b) :
    Continuous (fun x => ∫ t in a..b, f x t) := by
  have hc := continuous_parametric_integral_of_continuous (μ:=volume) hf
    (isCompact_Icc (a:=a) (b:=b))
  simp only [integral_Icc_eq_integral_Ioc] at hc
  simp only [intervalIntegral.integral_of_le h]
  exact hc

theorem parameter (hf : Continuous (Function.uncurry f)) (a b : ℝ) :
    Continuous (fun x => ∫ t in a..b, f x t) := by
  rcases le_total a b with h|h
  · exact parameter_forward hf h
  simp only [intervalIntegral.integral_symm b a]
  exact (parameter_forward hf h).neg

theorem change_var (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) :
    (∫ x in a..b, f x) = ∫ u in (0:ℝ)..1, f (a+(b-a)*u)*(b-a) :=
  (chart_change (J:=univ) (fixed a) (fixed b) 0 f hf).symm

theorem varying {l r : X → ℝ} (hl : Continuous l) (hr : Continuous r)
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ t in l x..r x, f x t) := by
  have hf' (x : X) : Continuous (f x) :=
    hf.comp ((continuous_const (y:=x)).prodMk continuous_id)
  have he : (fun x => ∫ t in l x..r x, f x t) =
      fun x => ∫ z in (0:ℝ)..1, f x (l x+(r x-l x)*z)*(r x-l x) :=
    funext fun x => change_var _ (hf' x) _ _
  rw [he]
  apply parameter
  exact (hf.comp (continuous_fst.prodMk
    ((hl.comp continuous_fst).add (((hr.sub hl).comp continuous_fst).mul continuous_snd)))).mul
      ((hr.sub hl).comp continuous_fst)

theorem wall_cont (w : Wall) : Continuous w.pos :=
  continuous_iff_continuousAt.mpr fun x => (w.moves x).continuousAt

theorem time_integral (l u : Wall) {f : X → ℝ → ℝ → ℝ}
    (hf : Continuous fun q : (X × ℝ) × ℝ => f q.1.1 q.1.2 q.2) :
    Continuous fun q : X × ℝ => ∫ x in l.pos q.2..u.pos q.2, f q.1 q.2 x :=
  varying (f:=fun q : X × ℝ => f q.1 q.2) ((wall_cont l).comp continuous_snd)
    ((wall_cont u).comp continuous_snd) hf

theorem twoD_cont (l u : Wall) {f : X → ℝ → ℝ → ℝ}
    (hf : Continuous fun q : (X × ℝ) × ℝ => f q.1.1 q.1.2 q.2)
    (t₀ t₁ : ℝ) : Continuous fun y => twoD l u t₀ t₁ (f y) :=
  parameter (f:=fun y t => ∫ x in l.pos t..u.pos t, f y t x)
    (time_integral l u (f:=f) hf) _ _

end Kasumi.BuriedWeak
#print axioms Kasumi.BuriedWeak.parameter_forward
#print axioms Kasumi.BuriedWeak.parameter
#print axioms Kasumi.BuriedWeak.change_var
#print axioms Kasumi.BuriedWeak.varying
#print axioms Kasumi.BuriedWeak.wall_cont
#print axioms Kasumi.BuriedWeak.time_integral
#print axioms Kasumi.BuriedWeak.twoD_cont
