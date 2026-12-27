import FanSection

/-! The two axial halves exactly cancel the odd part of the relative velocity. Their even contributions retain the logarithmic memory of compression. -/
noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord
open intervalIntegral
open Buried (Gauge Train testSum measured transform)
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α r : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

def moment (t : ℝ) (n : ℕ) :=
  slipIntegral r t (middle h α r) 0 (core a p t) n+
  slipIntegral r t (inlet h α r) (core a p t) (meet a p t) n+
  slipIntegral r t (buffer a p α r) (meet a p t) (outer t) n+
  slipIntegral r t (outerLayer r) (outer t) 2 n

theorem opposite (t : ℝ) : moment h α (-1) t 1 = -moment h α 1 t 1 := by
  simp [moment,slipIntegral,term,middle,inlet,buffer,outerLayer,lift,still,
    Buried.middle,Buried.inlet,Buried.buffer,Buried.ambient,Buried.quiet,
    integral_neg]
  ring

variable (v : Probe) (i : I)
include ht hr
theorem core_local_all :
    ∀ y ∈ uIcc 0 (core a p t), Local (middle h α r) t (r*y) := by
  rw [uIcc_of_le (Buried.partition h ht).1.le]
  intro y hy
  exact middle_local h ht α r hr _ (by rw [←mul_assoc,←sq,hr,one_mul];exact hy.1)

theorem layer_measure :
    edgeHalf D B z r t (probe v i) =
      Buried.edgeHalf D (fun _ => z) 0 r t (compare v i B t)+
      oddWeight v i B*slipIntegral r t (outerLayer r) (outer t) 2 1+
      evenWeight v i*slipIntegral r t (outerLayer r) (outer t) 2 2+
      j i*defect v i z t := by
  have he := integrals v i D B z r (l:=outer t) (u:=2)
    (fun _ _ => outer_local ht r hr _) ht.1 (defect v i z t)
    (by intro x; simp [defect,outerLayer,lift,Buried.ambient])
  rw [edgeHalf,he]
  have hb : 2-outer t=span t := by unfold span outer; ring
  congr 1
  simp only [hb,outerLayer,lift,Buried.ambient]
  linear_combination j i*defect v i z t*span_reciprocal ht.1

theorem half_measure :
    interiorHalf h D B z α r t (probe v i)+edgeHalf D B z r t (probe v i) =
      Buried.innerHalf h D (fun _ => z) 0 α r t (compare v i B t)+
      Buried.edgeHalf D (fun _ => z) 0 r t (compare v i B t)+
      oddWeight v i B*moment h α r t 1+evenWeight v i*moment h α r t 2+j i*defect v i z t := by
  rw [interiorHalf,layer_measure ht D B z r hr v i,
    interior_measure v i D B z r (core_local_all h ht α r hr) ht.1 rfl,
    interior_measure v i D B z r (w:=inlet h α r) (fun _ _ => inlet_local h ht α r hr _) ht.1 rfl,
    interior_measure v i D B z r (w:=buffer a p α r) (fun _ _ => buffer_local h ht α r hr _) ht.1 rfl]
  simp only [moment,Buried.innerHalf,middle,inlet,buffer,still,lift]
  ring

end Kasumi.Fan
#print axioms Kasumi.Fan.opposite
#print axioms Kasumi.Fan.core_local_all
#print axioms Kasumi.Fan.layer_measure
#print axioms Kasumi.Fan.half_measure
