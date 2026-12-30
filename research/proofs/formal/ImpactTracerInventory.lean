import ImpactTracerWeak

/-! One constituent on one strip. The total gas mass grows at the
prescribed inflow rate. The masses of the liquid and solid are the
initial masses, also when the terminal section cuts a fan. -/
noncomputable section
namespace Kasumi.Impact.Solution
open Coupled Wedge Film MeasureTheory

def feed (S : Stack) (m : Matter) :=
  if m = .gas then S.gas.post.ρ * S.gas.v else 0

variable (d : Setup) {S : Stack} (w : Window S) (b i : Bool)

def stock (m : Matter) (t : ℝ) :=
  (match m with
    | .gas => -w.left * S.gas.post.ρ
    | .liquid => waterMass S
    | .solid => steelMass w) + t * feed S m

theorem mass_slice (t l r : ℝ) (B : Body) (ρ : ℝ) (hρ : ∀ z, B.ρ z = ρ) :
    slice t l r (test 1 (Channel.density.flow B)) = (r-l) * ρ := by
  simp [slice,test,Channel.flow,mass,hρ,Measure.real,Real.volume_Icc_pi,Fin.prod_univ_three]

theorem inventory_initial (m : Matter) :
    (initialMaterial d w b i m).sectionAt .density 1 w.start = stock w m w.start := by
  cases m with
  | gas =>
    have hp : S.gas.post.ρ * (S.gas.s - S.gas.v) = S.gas.a.ρ * S.gas.s := by
      change S.gas.a.ρ * S.gas.a.r S.gas.d * _ = _
      rw [mul_assoc]
      exact congrArg (S.gas.a.ρ * ·) (S.gas.a.mass S.gas.strong.le)
    simp only [initialMaterial,initialGas,Row.sectionAt,Row.volume,still_pos,path_pos,sub_zero,
      zero_add,stock,feed,if_true]
    rw [mass_slice _ _ _ S.incident S.gas.post.ρ (fun _ => rfl),
      mass_slice _ _ _ S.air S.gas.a.ρ (fun _ => rfl)]
    linear_combination w.start * hp
  | liquid =>
    simp only [initialMaterial,Row.sectionAt,Row.volume,still_pos,stock,feed]
    rw [mass_slice _ _ _ _ S.liquid.ρ (fun _ => rfl)]
    simp [waterMass,mul_comm]
  | solid =>
    simp only [initialMaterial,support,sheet,Row.sectionAt,Row.volume,still_pos,stock,feed]
    rw [mass_slice _ _ _ _ (S.solid.ρ / Solid.stretchRatio S.solid 0) (fun _ => rfl)]
    simp [steelMass,Solid.stretchRatio,mul_comm]

theorem inventory_change (m : Matter) (a e : ℝ) :
    stock w m e - stock w m a = (e-a) * feed S m := by
  unfold stock
  ring

theorem inventory_final (h : S.Oriented) (m : Matter) :
    (finalMaterial d w b i m).sectionAt .density 1 w.finish = stock w m w.finish := by
  have he := (material_balance d w b i (ψ := 1) h contDiff_const m (fun _ _ _ => rfl)).2
  have ht : (if m = .gas then inflowMass w w.start w.finish 1 else 0) =
      (w.finish - w.start) * feed S m := by
    rw [feed,inflowMass,span_one (ordered_time w).le]
    split <;> simp
  rw [inventory_initial,ht,←inventory_change w] at he
  simp only [show (1 : Scalar) = fun _ => 1 from rfl,dx,fderiv_const_apply,
    ContinuousLinearMap.zero_apply,mul_zero,Finset.sum_const_zero,integral_zero] at he
  linear_combination -he

theorem fixed_inventories (h : S.Oriented) :
    (finalMaterial d w b i .liquid).sectionAt .density 1 w.finish = waterMass S ∧
    (finalMaterial d w b i .solid).sectionAt .density 1 w.finish = steelMass w ∧
    w.gas.sectionAt .density 1 w.finish =
      -w.left * S.gas.post.ρ + w.finish * (S.gas.post.ρ * S.gas.v) := by
  refine ⟨?_,?_,inventory_final d w b i h .gas⟩ <;>
    simp [inventory_final d w b i h,stock,feed]

end Kasumi.Impact.Solution
#print axioms Kasumi.Impact.Solution.mass_slice
#print axioms Kasumi.Impact.Solution.inventory_initial
#print axioms Kasumi.Impact.Solution.inventory_change
#print axioms Kasumi.Impact.Solution.inventory_final
#print axioms Kasumi.Impact.Solution.fixed_inventories
