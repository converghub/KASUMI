import FanCalibration

/-! A continuous scalar observation is tested only on a two-parameter subfamily formed by varying two pressure levels independently. The remainder of the train stays fixed. Each proposed sensor passes this test. -/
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

open BuriedFV (quad Cell ConservesAverage)
open PhaseDrag (lap heat force)
open EulerRay (vel)
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ}
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

open BuriedFV (temperatureOf weight weight_pos col norm2 diss)

variable {x y δ c d : ℝ} {n : ℕ}

variable {H : List ℝ} {q r : Cell}

variable (T : Train a) (σ : Policy)

open BuriedFV (Components Within closeSum)
variable {N n : ℕ} {K ε u : ℝ} (hs : Schedule a 0 H)

variable (hu : u ∈ Icc (0:ℝ) (window a)) (ha : α ≠ 0)

open BuriedFV (copies copied_sum lower_admits upper_admits)

def twin (n : ℕ) {p q : ℝ} (hp : Admits a p) (hq : Admits a q) : Train a where
  points := List.replicate n p ++ List.replicate n q ++ T.points
  valid := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx|hx)|hx
    · exact (List.mem_replicate.mp hx).2.symm ▸ hp
    · exact (List.mem_replicate.mp hx).2.symm ▸ hq
    exact T.valid x hx

def parameterBox (a : Range) := Icc a.lo a.hi ×ˢ Icc a.lo a.hi
def continuousScalar (n : ℕ) (E : Train a → ℝ) :=
  ∃ f : Channels → ℝ, ContinuousOn f (parameterBox a) ∧
    ∀ p q (hp : Admits a p) (hq : Admits a q), E (twin T n hp hq)=f (p,q)

variable {p q : ℝ} (hp : Admits a p) (hq : Admits a q)

theorem twin_length (n : ℕ) :
    (twin T n hp hq).points.length = n+n+T.points.length := by simp [twin,add_assoc]

theorem twin_sum (n : ℕ) (f : ℝ → ℝ) :
    testSum (twin T n hp hq).points f = n*f p+n*f q+testSum T.points f := by
  simp [twin,testSum,List.map_replicate,List.sum_replicate,nsmul_eq_mul,add_assoc]

theorem twin_space (n : ℕ) (ht : 0 ≤ t) :
    spatialError D B z α L hL (twin T n hp hq) t =
      (n+n+T.points.length:ℕ)*multiplier a α*(thin t-1)-
      4*t*(n*p+n*q+Buried.powers T.points 1+3*(n+n+T.points.length:ℕ)) := by
  rw [spatial_error _ _ _ _ _ _ _ ht,scaled,twin_length,Buried.powers,twin_sum,
    pow_one,pow_one]
  rfl

theorem twin_shock (n : ℕ) (ht : t ∈ Icc 0 (window a)) :
    readShock D B z α L hL (twin T n hp hq) t =
      4*t*(n*rate p+n*rate q+testSum T.points rate) := by
  rw [shock_link _ _ _ _ _ _ _ _ ht,Buried.shock_sum _ _ _ _ _ _ _ _ ht,twin_sum]

theorem continuous_rise (a : Range) : ContinuousOn rate (Icc a.lo a.hi) := by
  unfold rate
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ hx =>
    (by linarith only [strong (a:=a) hx]))

theorem continuous_partner (a : Range) : ContinuousOn partner (Icc a.lo a.hi) :=
  (continuousOn_id.sub continuousOn_const).sub (continuous_rise a)

theorem continuous_sum (n : ℕ) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a.lo a.hi)) :
    ContinuousOn (fun v : Channels => 4*lag a u*(n*f v.1+n*f v.2+testSum T.points f))
      (parameterBox a) := by
  have h₁ := hf.comp continuous_fst.continuousOn (show MapsTo Prod.fst (parameterBox a)
      (Icc a.lo a.hi) from fun _ hx => hx.1)
  have h₂ := hf.comp continuous_snd.continuousOn (show MapsTo Prod.snd (parameterBox a)
      (Icc a.lo a.hi) from fun _ hx => hx.2)
  exact continuousOn_const.mul (((continuousOn_const.mul h₁).add
    (continuousOn_const.mul h₂)).add continuousOn_const)

include hu ha
theorem continuous_pair (n : ℕ) :
    continuousScalar T n (fun U => (signals D B z α U u).1) ∧
    continuousScalar T n (fun U => (signals D B z α U u).2) := by
  refine ⟨⟨_,continuous_sum (u:=u) T n rate (continuous_rise a),?_⟩,
    ⟨_,continuous_sum (u:=u) T n partner (continuous_partner a),?_⟩⟩ <;>
    intro p q hp hq <;> simp only [signals_exact hu D B z α ha,expected,twin_sum]

end Kasumi.Fan
#print axioms Kasumi.Fan.twin_length
#print axioms Kasumi.Fan.twin_sum
#print axioms Kasumi.Fan.twin_space
#print axioms Kasumi.Fan.twin_shock
#print axioms Kasumi.Fan.continuous_rise
#print axioms Kasumi.Fan.continuous_partner
#print axioms Kasumi.Fan.continuous_sum
#print axioms Kasumi.Fan.continuous_pair
