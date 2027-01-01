import bath_crossing

noncomputable section
namespace Kasumi.Bath
open Set MeasureTheory
open Kasumi.Antiplane


open Kasumi.Release Filter
open scoped Topology

/-- Derivative in the material coordinate X. Each row is a derivative
of a Lagrange basis in q = 100*(1+2*X)-87. -/
def probeCurl (f : ℝ → ℝ) (X : ℝ) :=
  let q := 100*(1+2*X)-87
  200 * ((((4*q-30)*q+70)*q-50)/24*f 0.87 +
    (((4*q-27)*q+52)*q-24)/(-6)*f 0.88 +
    (((4*q-24)*q+38)*q-12)/4*f 0.89 +
    (((4*q-21)*q+28)*q-8)/(-6)*f 0.90 +
    (((4*q-18)*q+22)*q-6)/24*f 0.91)

theorem probe_deriv (f : ℝ → ℝ) (X : ℝ) :
    HasDerivAt (fun z => quartic f (1+2*z)) (probeCurl f X) X := by
  have a := ((((hasDerivAt_id' X).const_mul 2).const_add 1).const_mul 100).sub_const 87
  have b := a.sub_const 1
  have c := a.sub_const 2
  have d := a.sub_const 3
  have e := a.sub_const 4
  have m := ((((b.mul c).mul d).mul e).div_const 24).mul_const (f 0.87)
  have n := ((((a.neg.mul c).mul d).mul e).div_const 6).mul_const (f 0.88)
  have r := ((((a.mul b).mul d).mul e).div_const 4).mul_const (f 0.89)
  have s := ((((a.neg.mul b).mul c).mul e).div_const 6).mul_const (f 0.90)
  have t := ((((a.mul b).mul c).mul d).div_const 24).mul_const (f 0.91)
  convert ((m.add n).add (r.add s)).add t using 1
  unfold probeCurl
  ring

theorem measured_curl {d : Branch} {β : ℝ} {u : Flow} {A : ℝ → ℝ}
    (hβ : β ∈ slab) (h : PacketRun d β A u) :
    deriv (sectionV u) (originX d) = probeCurl (waterV u (1/16)) (originX d) := by
  have hc : Continuous (fun X : ℝ => 1+2*X) := by fun_prop
  have hh : ∀ᶠ X in 𝓝 (originX d), 1+2*X ∈ Ioo (0.87:ℝ) 0.925 :=
    hc.continuousAt.eventually (isOpen_Ioo.mem_nhds (inside_packet d))
  apply HasDerivAt.deriv
  apply (probe_deriv _ _).congr_of_eventuallyEq
  filter_upwards [hh] with X hX
  exact (exact_quartic hβ h _ ⟨hX.1.le,hX.2.le⟩).symm

theorem probe_difference (f g : ℝ → ℝ) (X : ℝ) :
    probeCurl f X - probeCurl g X = probeCurl (f-g) X := by
  simp only [probeCurl,Pi.sub_apply]
  ring

end Kasumi.Bath
end
#print axioms Kasumi.Bath.probe_deriv
#print axioms Kasumi.Bath.measured_curl
#print axioms Kasumi.Bath.probe_difference
