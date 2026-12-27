import FanSmooth

/-! The two side states at a tile boundary are generally distinct. The trace is a contact with zero relative mass flux. No artificial identification of tangential velocity is made at contacts. -/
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
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α r : ℝ) (hr : r^2=1) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)

open Buried (Material material)

theorem center (t : ℝ) (u : ℝ) :
    Material (g L hL) D (value D B z (middle h α r) t 0) (value D B z (middle h α u) t 0) :=
  material _ _ _ _ (fun _ => rfl) (fun _ => add_zero D) (fun _ => add_zero D)

theorem inner_contact (t : ℝ) :
    Material (g L hL) (D-r) (value D B z (inlet h α r) t (r*meet a p t))
      (value D B z (buffer a p α r) t (r*meet a p t)) :=
  material _ _ _ _ (fun _ => rfl) (fun _ => (sub_eq_add_neg D r).symm)
    (fun _ => (sub_eq_add_neg D r).symm)

include ht in
theorem outer_contact (p : ℝ) :
    Material (g L hL) (D-r) (value D B z (buffer a p α r) t (r*outer t))
      (value D B z (outerLayer r) t (r*outer t)) := by
  refine material _ _ _ _ (fun _ => rfl) (fun _ => (sub_eq_add_neg D r).symm) ?_
  intro i
  change D + thin t*(r*outer t-2*r)=_
  unfold outer
  linear_combination -r*reciprocal ht.1

theorem end_speed (t : ℝ) (i : I) :
    (value D B z (outerLayer r) t (r*2) i).v 0 = D := by
  simp [value,state,outerLayer,lift,Buried.ambient,mul_comm]

theorem glue (t u : ℝ) :
    Material (g L hL) D (value D B z (outerLayer r) t (r*2))
      (value D B z (outerLayer u) t (u*2)) :=
  material _ _ _ _ (fun _ => rfl) (end_speed D B z r t) (end_speed D B z u t)

theorem edge_mach (M : ℝ) (hm : 0 ≤ M) :
    let q := value (M*√2) 0 0 (outerLayer r) 0 (r*2) 1
    √((∑ k, q.v k^2)*q.ρ/(2*q.p))=M := by
  have hδ : thin 0=1 := by simp [density_thin le_rfl]
  change √_ = M
  simp [value,state,density,pressure,outerLayer,lift,Buried.ambient,hδ,j,s,Fin.sum_univ_three,
    mul_comm r 2,mul_pow,hm]
  ring_nf
  simp [sqrt_sq hm]

end Kasumi.Fan
#print axioms Kasumi.Fan.center
#print axioms Kasumi.Fan.inner_contact
#print axioms Kasumi.Fan.outer_contact
#print axioms Kasumi.Fan.end_speed
#print axioms Kasumi.Fan.glue
#print axioms Kasumi.Fan.edge_mach
