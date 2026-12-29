import ImpactFieldBoundary

/-! One volume integral contains both strip tests and both constituents.
Bulk compression is integrated on the selected branches. Work on the
moving fronts remains a separate trace term. -/
noncomputable section
namespace Kasumi.Impact.Film
open Coupled Wedge MeasureTheory

variable (d : Setup) {S : Stack} (w : Window S)

theorem integrate_four {u : Bool → Bool → Scalar} {G : Bool → Bool → ℝ → ℝ → Ribbon → ℝ}
    (h : ∀ b i, IntegrableOn (u b i) w.box volume ∧
      (∫ z in w.box, u b i z) = timeline w (G b i)) :
    IntegrableOn (fun z => four fun b i => u b i z) w.box volume ∧
    (∫ z in w.box, four fun b i => u b i z) =
      timeline w (fun a e T => four fun b i => G b i a e T) := by
  obtain ⟨il,pl⟩ := h false false
  obtain ⟨ir,pr⟩ := h false true
  obtain ⟨jl,ql⟩ := h true false
  obtain ⟨jr,qr⟩ := h true true
  refine ⟨(il.add ir).add (jl.add jr),?_⟩
  simp only [four,both]
  have eqn := integral_add (il.add ir) (jl.add jr)
  simp only [Pi.add_apply] at eqn
  rw [eqn,integral_add il ir,integral_add jl jr,pl,pr,ql,qr]
  unfold timeline
  ring

def pairing (j : Channel) (φ : Bool → Scalar) : Scalar :=
  fun z => four fun b i => Wedge.work (φ b) (flux d w b i j) z

def bulkWork (φ : Bool → Scalar) : Scalar :=
  fun z => four fun b i => φ b z * reversible (field d w b i z) z

def frontWork (φ : Bool → Scalar) :=
  timeline w fun a e T => four fun b i =>
    (sheet d b i T).surfaces (fun L c _ => span a e L (φ b) * c)

variable (j : Channel) (φ : Bool → Scalar)

theorem pairing_integral (h : S.Oriented) (hn : Nonexpanding S)
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) :
    IntegrableOn (pairing d w j φ) w.box volume ∧
    (∫ z in w.box, pairing d w j φ z) = integral d w j φ :=
  integrate_four w (u := fun b i => Wedge.work (φ b) (flux d w b i j))
    (G := fun b i a e T => (sheet d b i T).weak a e j (φ b))
    (fun b i => field_work d w b i j h hn (hp b))

theorem work_decomposition (h : S.Oriented) (hn : Nonexpanding S)
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) :
    IntegrableOn (bulkWork d w φ) w.box volume ∧
    (∫ z in w.box, bulkWork d w φ z) + frontWork d w φ = reversibleWork d w φ := by
  obtain ⟨hi,he⟩ := integrate_four w
    (u := fun b i z => φ b z * reversible (field d w b i z) z)
    (G := fun b i a e T => (sheet d b i T).compression a e (φ b))
    (fun b i => field_dilation d w b i h hn (hp b))
  refine ⟨hi,?_⟩
  unfold bulkWork
  rw [he]
  simp only [frontWork,reversibleWork,timeline,compression,four,both,Row.reversible]
  ring

theorem physical (h : S.Oriented) (hn : Nonexpanding S)
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ) (hs : OuterZero w φ) :
    (∫ z in w.box, four fun b i => Wedge.work (φ b) (flux d w b i j) z) +
      j.weight * (reversibleWork d w φ + timeline w (fun a e => generated d a e φ)) = 0 := by
  obtain ⟨h₀,h₁,hb⟩ := field_boundary w d j hs
  have eqn := interaction d w j φ h hn hp hc
  rw [h₀,h₁,hb,sub_zero,add_zero,←(pairing_integral d w j φ h hn hp).2] at eqn
  exact eqn

theorem physical_five (h : S.Oriented) (hn : Nonexpanding S)
    (hp : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Joined φ) (hs : OuterZero w φ) :
    (∫ z in w.box, pairing d w .caloric φ z) + (∫ z in w.box, bulkWork d w φ z) +
      frontWork d w φ + 2 * both (fun b => w.heat (φ b)) +
      timeline w (fun a e => dragLoss d a e φ) +
      timeline w (fun a e => liquidLoss d a e φ) +
      timeline w (fun a e => solidLoss d a e φ) +
      timeline w (fun a e => slipLoss d a e φ) = 0 := by
  have k := physical d w .caloric φ h hn hp hc hs
  rw [Channel.weight,one_mul,←(work_decomposition d w φ h hn hp).2] at k
  rw [←shock_integral d w φ hn]
  unfold pairing
  simp only [timeline,generated] at k ⊢
  linear_combination k

end Kasumi.Impact.Film
#print axioms Kasumi.Impact.Film.integrate_four
#print axioms Kasumi.Impact.Film.pairing_integral
#print axioms Kasumi.Impact.Film.work_decomposition
#print axioms Kasumi.Impact.Film.physical
#print axioms Kasumi.Impact.Film.physical_five
