import quad_window_drag

/-! A centered quartic turns all eight entries into affine functions
of three moment values. The time-dependent drift cancels exactly from
the aggregate, but remains visible in the drag and spatial entries. -/
noncomputable section

namespace Kasumi.Drive.Window
open General Coupled MeasureTheory

/-- The moment inputs are the first and second transverse products u,v
and the temporal exponential integral t, in that order. -/
def values {K : Type*} [Field K] [LinearOrder K]
    (R M b a x u v t space time stopped : K) : Fin 8 → K :=
  let W := 16*R/15
  let s := M-x
  let A := area R s
  let d := 4*t*W^3
  let y := b^2+a^2
  let P := (4*x^2-1)/6
  let H := 2*(x^2-1)^3/(9*x*(x^2+2))
  let D := d + 44*y*(16*R^3/105)*W^3 +
    W^2/2 * (transverseValue W x (speed x true) u v +
      transverseValue W x (speed x false) u v)
  let G := (2+4*y)*W^4 + d - s*(P-1/2)*A
  ![H*(exposure R s*u), D, (2+2*b^2)*W^4, (2*b^2+4*a^2)*W^4,
    2*A, space-G, time-space, stopped-time]

def ledger (R M Y Z b a x : ℝ) (d : Readouts) :=
  values R M b a x (moment R (-Z/x)*moment R (Y/x))
    (moment R (2*(-Z/x))*moment R (2*(Y/x))) (moment R (-4))
    d.space d.time d.stopped

theorem cast_values (R M b a x u v t s h p : ℚ) (i : Fin 8) :
    ((values R M b a x u v t s h p i : ℚ) : ℝ) =
      values (R:ℝ) M b a x u v t s h p i := by
  fin_cases i <;>
    simp [values,transverseValue,speed,area,exposure,primitive]

variable {R x b a δ : ℝ} (M Y Z : ℝ) {p : Active.Mixed}

theorem canonical (hr : 0 < R) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x) (d : Readouts) :
    (field M Y Z b a x).eight (test R) d = ledger R M Y Z b a x d := by
  rw [Flow.eight,shock M Y Z hr hb ha hx,drag M Y Z b a hr hx,
    viscosity M Y Z hr hb ha hx,viscosity M Y Z hr hb ha hx,
    slip M Y Z hr hb ha hx,growth M Y Z b a hr hx]
  rfl

theorem closed (hr : 0 < R) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x)
    (d : Readouts) (hp : Onset.Closed (wave x) M Y Z b a δ p) :
    p.eight (test R) d = ledger R M Y Z b a x d := by
  rw [Heating.same_eight M Y Z hb ha hp,canonical M Y Z hr hb ha hx]

theorem closed_growth (hr : 0 < R) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x)
    (hp : Onset.Closed (wave x) M Y Z b a δ p) :
    p.growth (test R) = growthValue R M b a x :=
  (Heating.same_term M Y Z hb ha hp _ 0).trans (growth M Y Z b a hr hx)

theorem closed_work (hr : 0 < R) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x)
    (hp : Onset.Closed (wave x) M Y Z b a δ p) :
    p.reversible (test R) = Heating.work x * surface R M Y Z x :=
  (Heating.same_reversible M Y Z hp _).trans (work M Y Z hr hb ha hx)

theorem closed_outflow (hr : 0 < R) (hb : 0 ≤ b) (ha : 0 ≤ a) (hx : 1 < x)
    (d : Readouts) (hp : Onset.Closed (wave x) M Y Z b a δ p) :
    p.outflow (test R) = (∑ i, ledger R M Y Z b a x d i) - d.stopped +
      Heating.work x * surface R M Y Z x := by
  have h := Heating.balanced M Y Z hp (admissible hr) d
  rw [closed M Y Z hr hb ha hx d hp,closed_work M Y Z hr hb ha hx hp] at h
  linarith

section Affine

variable {K : Type*} [Field K] [LinearOrder K]

/-- The response to changes of the three moment inputs. -/
def changes (R M x du dv dt : K) : Fin 8 → K :=
  let W := 16*R/15
  let A := 2*(x^2-1)^3/(9*x*(x^2+2)) * exposure R (M-x)
  let B := -8*W^2*x*(speed x true + speed x false)
  let C := 5*W^2*((speed x true)^2+(speed x false)^2)
  let D := 4*W^3
  ![A*du, B*du + C*dv + D*dt, 0, 0, 0, -D*dt, 0, 0]

theorem values_difference [CharZero K] (r m b a x u v t u' v' t' s h p : K) :
    values r m b a x u v t s h p - values r m b a x u' v' t' s h p =
    changes r m x (u-u') (v-v') (t-t') := by
  funext i
  fin_cases i <;> simp [values,changes,transverseValue] <;> ring

theorem changes_sum (r m x du dv dt : K) :
    (∑ i, changes r m x du dv dt i) =
    changes r m x du dv 0 0 + changes r m x du dv 0 1 := by
  simp [Fin.sum_univ_succ,changes]

/-- The total of all eight entries is independent of the temporal exponential. -/
theorem common_drift [CharZero K] (r m b a x u v t t' s h p : K) :
    (∑ i, values r m b a x u v t s h p i) =
      ∑ i, values r m b a x u v t' s h p i := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  change (∑ i, (values r m b a x u v t s h p - values r m b a x u v t' s h p) i) = 0
  rw [values_difference,changes_sum,sub_self,sub_self]
  simp [changes]

end Affine

end Kasumi.Drive.Window

#print axioms Kasumi.Drive.Window.cast_values
#print axioms Kasumi.Drive.Window.canonical
#print axioms Kasumi.Drive.Window.closed
#print axioms Kasumi.Drive.Window.closed_growth
#print axioms Kasumi.Drive.Window.closed_work
#print axioms Kasumi.Drive.Window.closed_outflow
#print axioms Kasumi.Drive.Window.values_difference
#print axioms Kasumi.Drive.Window.changes_sum
#print axioms Kasumi.Drive.Window.common_drift
