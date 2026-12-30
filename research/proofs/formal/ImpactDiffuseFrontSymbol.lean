import ImpactDiffuseFrontRates

/-!
Reduction of the full moving flux symbol. The energy and internal-energy rows agree on the
mechanical kernel and together enforce entropy transport.
-/
noncomputable section
namespace Kasumi.Impact.Atlas.DiffuseFront
open Coupled PhaseAffine MeasureTheory Set Filter
open scoped Topology
open Kasumi.Impact.Envelope

open Crossing (ν)
open Interface (Caloric)
open Interface.Germ (Agrees)
open CrystalStability (vectorLine vector_zero vector_derivative affine_rate dot_derivative)
open Flow (Qty)
variable (D : Regime) {u : Caloric} (h v : Vec) (s S : ℝ) (a b : Vec) (c : ℝ)

def fixedMass (h v : Vec) (S : ℝ) (a b : Vec) :=
  HasDerivAt (fun t => crossingX (vectorLine h a t) (vectorLine v b t) S) 0 0

theorem mass_iff (hp : 0 < h 0) :
    fixedMass h v S a b ↔ b 0 = crossingX h v S*a 0 := by
  have ht : HasDerivAt (fun t => crossingX (vectorLine h a t) (vectorLine v b t) S)
      ((b 0 - crossingX h v S*a 0)/(h 0)) 0 := by
    apply (((vector_derivative v b 0).sub_const S).div (vector_derivative h a 0)
      (by rw [vector_zero]; exact hp.ne')).congr_deriv
    rw [vector_zero,vector_zero,crossingX]
    field_simp
    exact Or.inl (sq _).symm
  refine ⟨fun h₁ => ?_,fun hh => ?_⟩
  · exact sub_eq_zero.mp ((div_eq_zero_iff.mp (ht.unique h₁)).resolve_right hp.ne')
  rw [hh,sub_self,zero_div] at ht
  exact ht

theorem strain_rate (hm : fixedMass h v S a b) (i : Axis) :
    HasDerivAt (fun t => fluxX D u (vectorLine h a t) (vectorLine v b t) (s+t*c) S (.strain i 0))
      (crossingX h v S*a i - b i) 0 := by
  unfold fixedMass at hm
  simp only [fluxX,axial,if_true,show ν 0 = 1 from rfl,one_mul]
  apply ((hm.mul (vector_derivative h a i)).sub (vector_derivative v b i)).congr_deriv
  simp [vector_zero]

theorem transverse_rate (hm : fixedMass h v S a b) (i k : Axis) (hk : k ≠ 0) :
    HasDerivAt (fun t => fluxX D u (vectorLine h a t) (vectorLine v b t) (s+t*c) S (.strain i k))
      0 0 := by
  have hn : ν k = 0 := by fin_cases k <;> simp_all [ν]
  simp only [fluxX,axial,if_neg hk,hn,zero_mul,sub_zero]
  unfold fixedMass at hm
  simpa only [zero_mul] using hm.mul_const (if i = k then 1 else 0)

theorem impulse_rate (hp : 0 < h 0) (hg : Agrees (caloric D) u (h 0) s)
    (hm : fixedMass h v S a b) (i : Axis) :
    HasDerivAt (fun t => fluxX D u (vectorLine h a t) (vectorLine v b t) (s+t*c) S (.impulse i))
      (crossingX h v S*b i - acoustic D h i*a i) 0 := by
  unfold fixedMass at hm
  apply ((hm.mul (vector_derivative v b i)).sub (force_rate D h s a c hp hg i)).congr_deriv
  simp [vector_zero]

theorem internal_rate (hp : 0 < h 0) (hg : Agrees (caloric D) u (h 0) s)
    (hm : fixedMass h v S a b) :
    HasDerivAt (fun t => fluxX D u (vectorLine h a t) (vectorLine v b t) (s+t*c) S .caloric)
      (-loadX u h s*b 0 + D.B*Real.exp s*(crossingX h v S*c)) 0 := by
  have hb := (mass_iff h v S a b hp).mp hm
  unfold fixedMass at hm
  apply (hm.mul (caloric_rate D h s a c hp hg)).congr_deriv
  simp only [vector_zero,zero_mul,zero_add,hb]
  ring

theorem energy_rate (hp : 0 < h 0) (hg : Agrees (caloric D) u (h 0) s)
    (hm : fixedMass h v S a b)
    (ha : ∀ i, b i = crossingX h v S*a i)
    (hb : ∀ i, acoustic D h i*a i = crossingX h v S*b i) :
    HasDerivAt (fun t => fluxX D u (vectorLine h a t) (vectorLine v b t) (s+t*c) S .energy)
      (D.B*Real.exp s*(crossingX h v S*c)) 0 := by
  have hf := dot_derivative (f:=fun t => forceX D u (vectorLine h a t) (s+t*c))
    (x:=fun i => acoustic D h i*a i) (force_rate D h s a c hp hg) (vector_derivative v b)
  have h₁ (w : Vec) : dot w b = crossingX h v S * dot w a := by
    simp only [dot,ha,Finset.mul_sum,mul_left_comm (w _) (crossingX h v S)]
  have h₂ : dot (fun i => acoustic D h i*a i) v = crossingX h v S * dot v b := by
    rw [show dot v b = dot b v by simp [dot,mul_comm]]
    simp only [dot,hb,mul_assoc,Finset.mul_sum]
  unfold fixedMass at hm
  apply ((hm.mul (total_rate D h v s a b c hp hg)).sub hf).congr_deriv
  simp only [vector_zero,zero_mul,add_zero,zero_add,h₂,h₁]
  ring

end Kasumi.Impact.Atlas.DiffuseFront
#print axioms Kasumi.Impact.Atlas.DiffuseFront.mass_iff
#print axioms Kasumi.Impact.Atlas.DiffuseFront.strain_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.transverse_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.impulse_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.internal_rate
#print axioms Kasumi.Impact.Atlas.DiffuseFront.energy_rate
