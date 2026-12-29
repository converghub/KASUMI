import ImpactCrystalRates

/-! Seven equations in a material coordinate parallel to ν, at unit
reference density. The three kinematic equations evolve h in I + h ⊗ ν.
Three further equations conserve momentum, and one conserves total
energy. All seven moving currents use the same material speed L. -/
noncomputable section
namespace Kasumi.Impact.CrystalStability
open Coupled Interface PhaseAffine
open Finset

def kinematicCurrent (L : ℝ) (h v : Vec) (i : Axis) := -v i - L * h i
def dynamicCurrent (A : Crystal) (ν : Vec) (u : Caloric) (L : ℝ) (h v : Vec) (s : ℝ)
    (i : Axis) := -materialForce A ν u h s i - L * v i
def totalCurrent (A : Crystal) (ν : Vec) (u : Caloric) (L : ℝ) (h v : Vec) (s : ℝ) :=
  -dot (materialForce A ν u h s) v - L * mechanical A ν u h v s

def PlaneKernel (A : Crystal) (ν : Vec) (u : Caloric) (L : ℝ) (h v : Vec) (s : ℝ)
    (a b : Vec) (c : ℝ) : Prop :=
  (∀ i, HasDerivAt (fun t => kinematicCurrent L (vectorLine h a t) (vectorLine v b t) i)
    0 0) ∧
  (∀ i, HasDerivAt (fun t => dynamicCurrent A ν u L (vectorLine h a t) (vectorLine v b t)
    (s+t*c) i) 0 0) ∧
  HasDerivAt (fun t => totalCurrent A ν u L (vectorLine h a t) (vectorLine v b t)
    (s+t*c)) 0 0

def PlaneSpeed (A : Crystal) (ν : Vec) (u : Caloric) (L : ℝ) (h v : Vec) (s : ℝ) : Prop :=
  ∃ a b c, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ PlaneKernel A ν u L h v s a b c

variable {ν : Vec} {A : Crystal} {u : Caloric} {δ s T C : ℝ}

theorem kinematic_rate (L : ℝ) (h v a b : Vec) (i : Axis) :
    HasDerivAt (fun t => kinematicCurrent L (vectorLine h a t) (vectorLine v b t) i)
      (-b i - L*a i) 0 :=
  (vector_derivative v b i).neg.sub ((vector_derivative h a i).const_mul L)

theorem dynamic_rate (hn : dot ν ν = 1) (hg : Gibbs A u (1-δ) s T C 0)
    (L : ℝ) (v a b : Vec) (c : ℝ) (i : Axis) :
    HasDerivAt (fun t => dynamicCurrent A ν u L (vectorLine (offset ν δ) a t)
      (vectorLine v b t) (s+t*c) i) (-acoustic A ν C a i - L*b i) 0 :=
  (force_derivative hn hg a c i).neg.sub ((vector_derivative v b i).const_mul L)

theorem total_rate (hn : dot ν ν = 1) (hg : Gibbs A u (1-δ) s T C 0)
    (L : ℝ) (v a b : Vec) (c : ℝ) :
    let P := materialForce A ν u (offset ν δ) s
    HasDerivAt (fun t => totalCurrent A ν u L (vectorLine (offset ν δ) a t)
      (vectorLine v b t) (s+t*c))
      (-(dot (acoustic A ν C a) v + dot P b) - L*(dot P a + T*c + dot v b)) 0 := by
  have h := dot_derivative
    (f:=fun t => materialForce A ν u (vectorLine (offset ν δ) a t) (s+t*c))
    (force_derivative hn hg a c) (vector_derivative v b)
  apply (h.neg.sub ((mechanical_derivative hn hg v a b c).const_mul L)).congr_deriv
  simp only [vector_zero,zero_mul,add_zero]

theorem total_reduction (hn : dot ν ν = 1) (hg : Gibbs A u (1-δ) s T C 0)
    {L : ℝ} {a b : Vec} (v : Vec) (c : ℝ)
    (ha : ∀ i, b i = -L * a i) (hb : ∀ i, acoustic A ν C a i = -L * b i) :
    HasDerivAt (fun t => totalCurrent A ν u L (vectorLine (offset ν δ) a t)
      (vectorLine v b t) (s+t*c)) (-L*T*c) 0 := by
  have h₁ (P : Vec) : dot P b = -L * dot P a := by
    simp only [dot,ha,mul_sum,mul_left_comm (P _) (-L)]
  have h₂ : dot (acoustic A ν C a) v = -L * dot v b := by
    rw [show dot v b = dot b v by simp [dot,mul_comm]]
    simp only [dot,hb,mul_assoc,mul_sum]
  apply (total_rate hn hg L v a b c).congr_deriv
  rw [h₂,h₁ (materialForce A ν u (offset ν δ) s)]
  ring

theorem kernel_iff (hn : dot ν ν = 1) (hg : Gibbs A u (1-δ) s T C 0) (ht : 0 < T)
    (L : ℝ) (v a b : Vec) (c : ℝ) :
    PlaneKernel A ν u L (offset ν δ) v s a b c ↔
      (∀ i, b i = -L*a i) ∧ (∀ i, acoustic A ν C a i = L^2*a i) ∧ (L = 0 ∨ c = 0) := by
  constructor
  · rintro ⟨hk,hm,he⟩
    have ha (i : Axis) : b i = -L*a i := by
      linarith only [(kinematic_rate L (offset ν δ) v a b i).unique (hk i)]
    have hb (i : Axis) : acoustic A ν C a i = -L*b i := by
      linarith only [(dynamic_rate hn hg L v a b c i).unique (hm i)]
    have h := (total_reduction hn hg v c ha hb).unique he
    refine ⟨ha,fun i => ?_,?_⟩
    · rw [hb,ha]
      ring
    have h' : L*c*T = 0 := by linarith only [h]
    exact mul_eq_zero.mp ((mul_eq_zero.mp h').resolve_right ht.ne')
  rintro ⟨ha,hb,hc⟩
  have hm (i : Axis) : acoustic A ν C a i = -L * b i := by rw [hb,ha]; ring
  refine ⟨fun i => (kinematic_rate L (offset ν δ) v a b i).congr_deriv ?_,
    fun i => (dynamic_rate hn hg L v a b c i).congr_deriv ?_,
    (total_reduction hn hg v c ha hm).congr_deriv ?_⟩
  · rw [ha]
    ring
  · rw [hm]
    ring
  rcases hc with rfl|rfl <;> ring

end Kasumi.Impact.CrystalStability
#print axioms Kasumi.Impact.CrystalStability.kinematic_rate
#print axioms Kasumi.Impact.CrystalStability.dynamic_rate
#print axioms Kasumi.Impact.CrystalStability.total_rate
#print axioms Kasumi.Impact.CrystalStability.total_reduction
#print axioms Kasumi.Impact.CrystalStability.kernel_iff
