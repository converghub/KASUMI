import TransferRational

/-! One exact comparison per scan. All scans use a common companion with dimension given by the number of hidden intervals. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a b : Range} {N K n k : ℕ} {D E : Jet} {A B S T : Train a} {x y z : ℝ}

variable {c : Range} {v w : ℝ} {ι : Type}

variable {B C d r t : ℝ}

variable {o e : ℝ}
variable {F : Subfield ℝ}
variable {q : ι → Channel ℝ}
variable {B₀ r₀ d₀ e₀ : ℚ}
variable {m : ℕ} {P : Fin m → Channel ℚ}
open Ray

def liftChannel (x : Channel ℚ) : Channel ℝ := ⟨x.degree,x.shift,x.error⟩
def liftAll (P : Fin m → Channel ℚ) (i : Fin m) := liftChannel (P i)

def checkReading (p : Cut.Vec ℚ (n+1)) (c : Channel ℚ) : Ordering :=
  signAt p (gain (n+1) c.degree c.shift) (c.degree+1) (2*c.error)

theorem reading_exact (hp : Ray.Root (companion (n+1) B₀ r₀) d)
    (c : Channel ℚ) (hc : 0≤(c.shift:ℝ)) :
    Rel (checkReading (companion (n+1) B₀ r₀) c)
      (sense (n+1) c.degree (c.shift:ℝ) d) (2*(c.error:ℝ)) := by
  have hg (j : ℕ) : 0≤gain (n+1) c.degree c.shift j := by
    have hh := gain_nonneg (n+1) c.degree j hc
    rw [←rational_gain] at hh
    exact_mod_cast hh
  have h := Ray.correct hp hg (c.degree+1) (2*c.error)
  simpa only [rational_gain,Rat.cast_mul,Rat.cast_ofNat,sense,checkReading] using h

def compareSet (n : ℕ) (B r : ℚ) (P : Fin m → Channel ℚ) : Fin m → Ordering :=
  if r=0 then fun i => Ray.cmp 0 (2*(P i).error)
  else
    let p := (PressureScan.cache (companion (n+1) B r)).get
    fun i => checkReading p (P i)

theorem all_exact (hn : 2≤n+1) (hB : (B₀:ℝ)=base a)
    (h : Valid (liftAll P)) (hv : Admits a v) (hr : (r₀:ℝ)=axis a (n+1) v)
    (i : Fin m) :
    Rel (compareSet n B₀ r₀ P i) (sense (n+1) (liftAll P i).degree (liftAll P i).shift
      ((v-a.lo)/4)) (2*(liftAll P i).error) := by
  rw [compareSet]
  split
  · rename_i hh
    rw [hh,Rat.cast_zero] at hr
    have he := (growing hn a).injOn hv (left a) (hr.symm.trans (zero_axis hn a).symm)
    rw [←visibility hn hv,he,bare hn]
    simpa only [Rat.cast_zero,Rat.cast_mul,Rat.cast_ofNat,liftAll,liftChannel] using
      compare_real 0 (2*(P i).error)
  rename_i hh
  have hx : a.lo<v := lt_of_le_of_ne hv.1 (by
    intro he
    rw [←he,zero_axis hn] at hr
    exact hh (by exact_mod_cast hr))
  have hp := root_correct (n:=n) (B₀:=B₀) (r₀:=r₀)
    (hB.symm ▸ floor_pos a) (d:=(v-a.lo)/4)
    (by linarith only [hx]) (by rw [hr,hB,axis,cutoff_value hn hv])
  rw [PressureScan.cache_eq]
  exact reading_exact hp _ (h.shift i)

end Kasumi.Buried.Moment.Higher.Transfer
#print axioms Kasumi.Buried.Moment.Higher.Transfer.reading_exact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.all_exact
