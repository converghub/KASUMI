import ImpactReleaseFieldIntegral
import ImpactFieldBoundary

/-! A weak balance on one box, with both strips and both constituents.
All reversible pressure work inside the release is a volume term.
Only the ordinary rows contribute moving-face work. -/
noncomputable section
namespace Kasumi.Impact.Film.Release
open Coupled Wedge MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S)

theorem integrate_four {u : Bool → Bool → Scalar} {G : Bool → Bool → ℝ → ℝ → Ribbon → ℝ}
    {m : Bool → Bool → ℝ} (h : ∀ b i, IntegrableOn (u b i) w.box MeasureTheory.volume ∧
      (∫ z in w.box, u b i z) = throughout w (G b i) + m b i) :
    IntegrableOn (fun z => four fun b i => u b i z) w.box MeasureTheory.volume ∧
    (∫ z in w.box, four fun b i => u b i z) =
      throughout w (fun a e T => four fun b i => G b i a e T) + four m := by
  obtain ⟨il,pl⟩ := h false false
  obtain ⟨ir,pr⟩ := h false true
  obtain ⟨jl,ql⟩ := h true false
  obtain ⟨jr,qr⟩ := h true true
  refine ⟨(il.add ir).add (jl.add jr),?_⟩
  simp only [four,both]
  have eqn := integral_add (il.add ir) (jl.add jr)
  simp only [Pi.add_apply] at eqn
  rw [eqn,integral_add il ir,integral_add jl jr,pl,pr,ql,qr]
  unfold throughout early
  ring

def pairing (j : Channel) (φ : Bool → Scalar) : Scalar :=
  fun z => four fun b i => Wedge.work (φ b) (flux d w b i j) z

def bulkWork (φ : Bool → Scalar) : Scalar :=
  fun z => four fun b i => φ b z * reversible (field d w b i z) z

def frontWork (φ : Bool → Scalar) :=
  throughout w fun a e T => four fun b i =>
    (sheet d b i T).surfaces (fun L c _ => span a e L (φ b) * c)

variable (j : Channel) (φ : Bool → Scalar)

theorem pairing_integral (h : S.Oriented) (hn : Expanding S)
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) :
    IntegrableOn (pairing d w j φ) w.box MeasureTheory.volume ∧
    (∫ z in w.box, pairing d w j φ z) = integral d w j φ := by
  rw [integral_split]
  exact integrate_four w (u := fun b i => Wedge.work (φ b) (flux d w b i j))
    (G := fun b i a e T => (sheet d b i T).weak a e j (φ b))
    (m := fun b i => (cell d S b i).weak S.arrive w.finish j (φ b))
    (fun b i => field_work d w b i j h hn (hp b))

theorem work_decomposition (h : S.Oriented) (hn : Expanding S)
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) :
    IntegrableOn (bulkWork d w φ) w.box MeasureTheory.volume ∧
    (∫ z in w.box, bulkWork d w φ z) + frontWork d w φ = reversibleWork d w φ := by
  obtain ⟨hi,he⟩ := integrate_four w
    (u := fun b i z => φ b z * reversible (field d w b i z) z)
    (G := fun b i a e T => (sheet d b i T).compression a e (φ b))
    (m := fun b i => (cell d S b i).compression S.arrive w.finish (φ b))
    (fun b i => field_dilation d w b i h hn (hp b))
  refine ⟨hi,?_⟩
  unfold bulkWork
  rw [he]
  simp only [frontWork,reversibleWork,throughout,early,compression,four,both,Row.reversible,
    cell,Row.surfaces,add_zero]
  ring

theorem field_boundary (hs : OuterZero w φ) :
    sectionAt d j φ (waiting w) w.start = 0 ∧
    terminal d w j φ w.finish = 0 ∧ boundary d w j φ = 0 := by
  refine ⟨four_zero (fun b _ => Row.end_zero _ _ (fun z h => hs b z (.inl h))),
    four_zero (fun b _ => Row.end_zero _ _ (fun z h => hs b z (.inr (.inl h)))),?_⟩
  have hz (a e : ℝ) (T : Ribbon)
      (h : ∀ b i, (sheet d b i T).west = still w.left ∧
        (sheet d b i T).east = still w.right) : outside d a e j φ T = 0 :=
    four_zero fun b i => exterior_zero w j hs b _ a e (h b i).1 (h b i).2
  rw [boundary,early,hz _ _ (waiting w) (fun _ _ => ⟨rfl,rfl⟩),
    hz _ _ (crossing w) (fun _ _ => ⟨w.gas_ends.1,rfl⟩),add_zero,zero_add]
  exact four_zero fun b i => exterior_zero w j hs b (after d w b i) _ _ w.gas_ends.1 rfl

theorem physical (h : S.Oriented) (hn : Expanding S)
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ) (hs : OuterZero w φ) :
    (∫ z in w.box, four fun b i => Wedge.work (φ b) (flux d w b i j) z) +
      j.weight * (reversibleWork d w φ + releases d w φ) = 0 := by
  obtain ⟨h₀,h₁,hb⟩ := field_boundary d w j φ hs
  have eqn := interaction d w j φ h hn hp hc
  rw [h₀,h₁,hb,sub_zero,add_zero,←(pairing_integral d w j φ h hn hp).2] at eqn
  exact eqn

end Kasumi.Impact.Film.Release
#print axioms Kasumi.Impact.Film.Release.integrate_four
#print axioms Kasumi.Impact.Film.Release.pairing_integral
#print axioms Kasumi.Impact.Film.Release.work_decomposition
#print axioms Kasumi.Impact.Film.Release.field_boundary
#print axioms Kasumi.Impact.Film.Release.physical
