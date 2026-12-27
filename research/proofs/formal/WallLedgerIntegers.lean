import WallLedgerCertificate

/-! Unit-conductance specialization for integer input and trial fields.
This layer relates exact signed incidence checks and integer Gram sums to
real velocities. Neither a spanning tree nor a declared tolerance is trusted. -/

noncomputable section
namespace Kasumi.WallLedger
open Kasumi.PressureWork Finset

variable {V E I : Type*}

structure Incidence (V E : Type*) where
  src : E → V
  dst : E → V

def unpack (s : ℝ) (a : I → ℤ) : Vec I := fun i => s*(a i : ℝ)
def twiceMinus (a b : I → ℤ) := fun i => b i+b i-a i

variable (m : Incidence V E)

def grid : Mesh V E where
  src := m.src
  dst := m.dst
  w := fun _ => 1
  s := fun _ => 0
  pos _ := one_pos
  nn _ := le_rfl

def step (a : E → ℤ) (p : V → ℤ) (e : E) := a e + p (m.src e) - p (m.dst e)
def gram [Fintype I] (a b : I → ℤ) : ℤ := ∑ i, a i * b i

theorem unpack_polar (s : ℝ) (a b : I → ℤ) :
    unpack s (twiceMinus a b) = polar (unpack s a) (unpack s b) := by
  funext i
  simp [polar,twiceMinus,unpack,mul_add,mul_sub]

theorem unpack_step (s : ℝ) (a : E → ℤ) (p : V → ℤ) :
    unpack s (step m a p) = corrected (grid m) (unpack s a) (unpack s p) := by
  funext e
  simp [step,unpack,corrected,mem_J,grad,grid]
  ring

variable [Fintype E]

theorem unpack_gram (s : ℝ) (a b : E → ℤ) :
    bil (R (grid m)) (unpack s a) (unpack s b) = s^2 * (gram a b : ℝ) := by
  rw [bil_sum,gram,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro e _
  simp [R,grid,unpack]
  ring

theorem unpack_norm (s : ℝ) (a : E → ℤ) :
    sqN (R (grid m)) (unpack s a) = s^2 * (gram a a : ℝ) :=
  unpack_gram m s a a

variable [DecidableEq V]

def netZ (a : E → ℤ) (i : V) : ℤ :=
  ∑ e, ((if m.dst e=i then 1 else 0) - (if m.src e=i then 1 else 0))*a e

def Accept (a : E → ℤ) (p : V → ℤ) (h : E → ℤ) :=
  ∀ i, netZ m h i = netZ m (step m a p) i

theorem unpack_net (s : ℝ) (a : E → ℤ) :
    B (grid m) (unpack s a) = unpack s (netZ m a) := by
  funext i
  rw [net,unpack,netZ,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases ht : m.src e=i <;> by_cases hh : m.dst e=i <;>
    simp [degreeWeight,grid,unpack,ht,hh]

theorem unpack_accept (s : ℝ) {a : E → ℤ} {p : V → ℤ} {h : E → ℤ}
    (hc : Accept m a p h) :
    Cert (grid m) (unpack s a) (unpack s p) (unpack s h) := by
  rw [Cert,←unpack_step,unpack_net,unpack_net,funext hc]

theorem polar_accept (s : ℝ) {a b : E → ℤ} {p q : V → ℤ} {k : E → ℤ}
    (hc : Accept m (twiceMinus a b) (twiceMinus p q) k) :
    Cert (grid m) (polar (unpack s a) (unpack s b))
      (polar (unpack s p) (unpack s q)) (unpack s k) := by
  rw [←unpack_polar,←unpack_polar]
  exact unpack_accept m s hc

end Kasumi.WallLedger

#print axioms Kasumi.WallLedger.unpack_polar
#print axioms Kasumi.WallLedger.unpack_step
#print axioms Kasumi.WallLedger.unpack_gram
#print axioms Kasumi.WallLedger.unpack_norm
#print axioms Kasumi.WallLedger.unpack_net
#print axioms Kasumi.WallLedger.unpack_accept
#print axioms Kasumi.WallLedger.polar_accept
