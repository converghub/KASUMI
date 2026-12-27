import WallLedgerIntegers

/-! Bridge from the integer recheck of two loads to all five scalar
bounds. In particular the square root need only be bounded from above by
an exact integer. -/

noncomputable section
namespace Kasumi.WallLedger
open Kasumi.PressureWork

structure Trace (V E : Type*) where
  u : E → ℤ
  v : E → ℤ
  p : V → ℤ
  t : V → ℤ
  h : E → ℤ
  k : E → ℤ

structure Totals where
  vv : ℤ
  cc : ℤ
  cz : ℤ
  A : ℤ
  B : ℤ
  C : ℤ

def Totals.convert (z : Totals) (s : ℝ) : Report :=
  ⟨s^2 * (↑(z.vv-z.cc : ℤ) : ℝ),s^2 * (↑(z.vv-z.cz : ℤ) : ℝ),
   s^2*z.A,s^2*z.B,s^2*z.C⟩

def Totals.limits (z : Totals) (s : ℝ) (T : ℤ) (excess err : ℝ) : Prop :=
  let r := z.convert s
  let center := 2*r.base + r.C
  let t := s^2*T
  Region r excess err ∧ r.shift ≤ excess ∧ excess ≤ r.shift + r.A ∧
    max 0 ((center-t)/2) ≤ err ∧ err ≤ (center+t)/2

variable {V E : Type*} [Fintype E] (m : Incidence V E) (w : Trace V E)

def totals : Totals :=
  let c := step m w.u w.p
  let z := step m (twiceMinus w.u w.v) (twiceMinus w.p w.t)
  ⟨gram w.v w.v,gram c c,gram c z,gram w.h w.h,gram w.k w.k,gram w.h w.k⟩

variable (s : ℝ)

theorem convert_read :
    (totals m w).convert s =
    read (grid m) (unpack s w.u) (unpack s w.v) (unpack s w.h) (unpack s w.k)
      (unpack s w.p) (polar (unpack s w.p) (unpack s w.t)) := by
  dsimp only [totals,Totals.convert,read,drift,offset]
  simp only [←unpack_polar,←unpack_step,unpack_norm,unpack_gram,Int.cast_sub,mul_sub]

theorem upward_round {T : ℤ}
    (ht : (totals m w).A * (totals m w).B ≤ T^2) :
    sqN (R (grid m)) (unpack s w.h) * sqN (R (grid m)) (unpack s w.k) ≤ (s^2 * T)^2 := by
  have h : (gram w.h w.h : ℝ) * (gram w.k w.k : ℝ) ≤ (T:ℝ)^2 := by
    exact_mod_cast ht
  rw [unpack_norm,unpack_norm,mul_pow,mul_mul_mul_comm,←pow_two]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

variable [Fintype V] [DecidableEq V]

def Checked :=
  Accept m w.u w.p w.h ∧ Accept m (twiceMinus w.u w.v) (twiceMinus w.p w.t) w.k

theorem verified {T : ℤ} (hc : Checked m w) (ht : 0 ≤ T)
    (ht' : (totals m w).A * (totals m w).B ≤ T^2) :
    (totals m w).limits s T
      (kinetic (grid m) (unpack s w.u) (unpack s w.v))
      (distanceSq (grid m) (unpack s w.u) (unpack s w.v)) := by
  have hu := unpack_accept m s hc.1
  have hz := polar_accept m s hc.2
  have hk := signed_interval _ hu (unpack s w.v)
  have hd := distance_interval _ hu hz (by positivity) (upward_round m w s ht')
  unfold Totals.limits
  rw [convert_read]
  exact ⟨simultaneous _ hu hz,hk.1,hk.2,hd⟩

theorem verified_pressure (hc : Checked m w) (a : Vec V) :
    let c := corrected (grid m) (unpack s w.u) a
    let base := sqN (R (grid m)) c - s^2 * (totals m w).cc
    let pressure := pressureSq (grid m) (unpack s w.u) a
    max 0 base ≤ pressure ∧ pressure ≤ base+s^2*(totals m w).A := by
  have hh := pressure_interval _ (unpack_accept m s hc.1) a
  dsimp only at hh ⊢
  rw [←unpack_step,unpack_norm,unpack_norm] at hh
  exact hh

end Kasumi.WallLedger

#print axioms Kasumi.WallLedger.convert_read
#print axioms Kasumi.WallLedger.upward_round
#print axioms Kasumi.WallLedger.verified
#print axioms Kasumi.WallLedger.verified_pressure
