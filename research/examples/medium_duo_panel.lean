import medium_duo_law
import medium_steps

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

/-- Contract the constant drag matrix before evaluating any interval.
No velocity sign assumption is used. -/
def packed (m n l A B : ℝ) (s : State Duo) : State Duo :=
  let b := s.1 1
  let x := s.2.1 0
  let y := s.2.1 1
  let u := x + 2*y
  let r := max (-u) 0
  let M := Reaction.mach r
  let p := M*r
  let ratio := (M^2-1)/(M^2+2)
  let c := 1 + max (heat s.2.2) 0
  let k := A*b+B*b^2*b
  let D := m*l-n^2
  let dx := ((l-2*n)*p-c*((3*l-17*n/4)*x+(17*l/4-121*n/16)*y)+n*k)/D
  let dy := ((2*m-n)*p-c*((17*m/4-3*n)*x+(121*m/16-17*n/4)*y)-m*k)/D
  (s.2.1,vec2 dx dy,![c*(x+y)^2,c*u^2,c*(x+5*y/4)^2,c*y^2],
    p*r*ratio/2, M*ratio,p*u+r*(1+p)/2)

def packedLake (α : ℝ) := packed (mass0 lake + α) (mass1 lake) (mass2 lake + α)
  (momentA lake) (momentB lake)

theorem gram_forcing (s : State Duo) :
    let v := s.2.1
    let p := Reaction.push (-(v 0 + 2*v 1))
    let c := 1 + max (heat s.2.2) 0
    forcing s 0 = p - c*(3*v 0 + 17*v 1/4) ∧
    forcing s 1 = 2*p - c*(17*v 0/4 + 121*v 1/16) := by
  have h0 : (∑ i, channel i 0 * readout (channel i) s.2.1) =
      3*s.2.1 0 + 17*s.2.1 1/4 := by
    rw [Fin.sum_univ_four]
    change 1*(1*s.2.1 0 + 1*s.2.1 1) + 1*(1*s.2.1 0 + 2*s.2.1 1) +
      1*(1*s.2.1 0 + 5/4*s.2.1 1) + 0*(0*s.2.1 0 + 1*s.2.1 1) = _
    ring
  have h1 : (∑ i, channel i 1 * readout (channel i) s.2.1) =
      17*s.2.1 0/4 + 121*s.2.1 1/16 := by
    rw [Fin.sum_univ_four]
    change 1*(1*s.2.1 0 + 1*s.2.1 1) + 2*(1*s.2.1 0 + 2*s.2.1 1) +
      5/4*(1*s.2.1 0 + 5/4*s.2.1 1) + 1*(0*s.2.1 0 + 1*s.2.1 1) = _
    ring
  simp only [forcing,h0,h1]
  simp only [readout,vec2_zero,vec2_one,one_mul,mul_one,mul_comm _ (2:ℝ),
    and_self]

theorem compression_forms (u : ℝ) :
    let r := max (-u) 0
    let M := Reaction.mach r
    let p := M*r
    let ratio := (M^2-1)/(M^2+2)
    (Reaction.heat (-u), Sweep.reversible (-u), Sweep.supply 0 u) =
      (p*r*ratio/2,M*ratio,p*u+r*(1+p)/2) := by
  simp only [Reaction.heat,Sweep.reversible,Sweep.supply,zero_sub,Reaction.push,
    Prod.mk.injEq,and_true]
  constructor
  · field_simp; left; ring
  · field_simp; ring

theorem packed_eq (I : Inertia duoKernel lake) : field (twin I) = packedLake I.weight := by
  funext s
  rw [twin_field]
  obtain ⟨h0,h1⟩ := gram_forcing s
  simp only [twinField,h0,h1,packedLake,packed,compression_forms,Prod.mk.injEq,true_and,and_true,readout,vec2_zero,vec2_one,one_mul,
    invert2,determinant2,Reaction.push]
  constructor
  · apply congrArg₂ vec2 <;> ring
  · funext i
    fin_cases i
    · change _ * ((1:ℝ)*s.2.1 0+1*s.2.1 1)^2 = _ * (s.2.1 0+s.2.1 1)^2
      ring
    · change _ * ((1:ℝ)*s.2.1 0+2*s.2.1 1)^2 = _ * (s.2.1 0+2*s.2.1 1)^2
      ring
    · change _ * ((1:ℝ)*s.2.1 0+5/4*s.2.1 1)^2 = _ * (s.2.1 0+5*s.2.1 1/4)^2
      ring
    · change _ * ((0:ℝ)*s.2.1 0+1*s.2.1 1)^2 = _ * (s.2.1 1)^2
      ring

theorem packed_enclosure (I : Inertia duoKernel lake) (x : ℝ → State Duo)
    (hx : ∀ t, 0 ≤ t → Weak (twin I) (vec2 0 1) 0 t x)
    {X V : Set (State Duo)} {T : ℝ} (hs : start (vec2 0 1) 0 ∈ X)
    (h : Panels (packedLake I.weight) X T V) : x T ∈ V := by
  rw [← packed_eq I] at h
  have hd := fun t ht => (weak_iff.mp (hx t ht)).2 t (right_mem_Icc.mpr ht)
  exact (panel_bound (x:=x) (fun t ht => (hd t ht).2)
    (fun t ht => (field_lip _ _ (hd t ht).1).at_continuous)
    (by rw [(hx _ le_rfl).1]; exact hs) h).2

theorem all_heights {q p : Duo} {r s : ℝ} (hr : |q 0-p 0| ≤ r) (hs : |q 1-p 1| ≤ s)
    {z : ℝ} (hz : |z| ≤ 1) :
    |(q 0 + profile z * q 1) - (p 0 + profile z * p 1)| ≤ r+2*s ∧
    |2*z*q 1 - 2*z*p 1| ≤ 2*s := by
  obtain ⟨h,k⟩ := surface_error _ _ _ hs z hz
  rw [add_sub_add_comm]
  exact ⟨(abs_add_le _ _).trans (add_le_add hr h),k⟩

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.gram_forcing
#print axioms Kasumi.FreeBoundary.Medium.compression_forms
#print axioms Kasumi.FreeBoundary.Medium.packed_eq
#print axioms Kasumi.FreeBoundary.Medium.packed_enclosure
#print axioms Kasumi.FreeBoundary.Medium.all_heights
