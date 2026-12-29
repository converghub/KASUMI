import CompareFV

/-! A unit cell following the common liquid velocity. Two unit masses carry
opposite transverse velocities. Reciprocal drag converts relative kinetic
energy to internal energy in this closed subsystem. The separate shear,
slip and normal wave terms of the film are outside this calculation. -/
noncomputable section
namespace Kasumi.Impact.Relax
open CompareFV FaceHeat

abbrev Cell := State Unit Bool Unit

def gas (_ : Bool) : StiffPhase.EOS := ⟨2,0,0,1,by norm_num,le_rfl,zero_lt_one⟩
def orient (i : Bool) : ℝ := if i then 1 else -1

def state (u x : ℝ) : Cell where
  m _ _ := 1
  u _ i _ := orient i * x
  E _ _ := 1 + u^2/2
  T _ _ := 1 + (u^2-x^2)/2

def flux : Flux Unit Empty Bool Unit where
  left := Empty.elim
  right := Empty.elim
  mass := Empty.elim
  energy := Empty.elim
  diff := Empty.elim
  pressure := Empty.elim
  k _ i j := if i = j then 0 else 1/2
  h _ _ _ := 0

def closed : OpenFV.Input Unit Bool Unit :=
  ⟨fun _ _ => 0,fun _ _ _ => 0,fun _ _ => 0⟩

def scheme : Scheme Unit Empty Bool Unit :=
  ⟨fun _ => 1,fun _ => zero_lt_one,fun _ _ => flux,fun _ _ => closed⟩

def decay (u a s : ℝ) := u * Real.exp (a-s)
def grid (a h : ℝ) (n : ℕ) := a + n*h
def be (u h : ℝ) (n : ℕ) := u / (1+h)^n
def curve (u a s : ℝ) := state u (decay u a s)
def track (u : ℝ) (w : ℕ → ℝ) (n : ℕ) := state u (w n)
def residual (h x y : ℝ) := (1+h)*y - x

def Admissible (u : ℝ) (w : ℕ → ℝ) (N : ℕ) :=
  w 0 = u ∧ ∀ i, i ≤ N → |w i| ≤ u

variable {u x : ℝ}

theorem physical (hx : |x| ≤ u) : Physical gas scheme.V (state u x) := by
  have hs : x^2 ≤ u^2 := sq_le_sq.mpr (hx.trans (le_abs_self _))
  refine ⟨fun _ _ => zero_lt_one,fun c i => ?_,fun c i => ?_⟩
  · change 0 < 1 + (u^2-x^2)/2
    linarith only [hs]
  cases i <;> simp [state,gas,PhaseDrag.sq,orient] <;> ring

theorem resistance (c : Unit) : PhaseDrag.Law (flux.k c) := by
  constructor
  · intro i j
    simp [flux,eq_comm]
  intro i j
  simp only [flux]
  split <;> norm_num

theorem exchange (c : Unit) : PhaseDrag.Law (flux.h c) :=
  ⟨fun _ _ => rfl,fun _ _ => le_rfl⟩

theorem no_mass (c : Unit) (i : Bool) : massRate flux c i + closed.m c i = 0 := by
  simp [massRate,net,closed]

theorem acceleration (u x : ℝ) (c : Unit) (i : Bool) (j : Unit) :
    momentumRate (state u x) flux c i j + closed.p c i j = -(orient i * x) := by
  cases i <;> simp [momentumRate,net,PhaseDrag.force,PhaseDrag.lap,
    flux,state,closed,orient,Fintype.sum_bool] <;> ring

theorem heating (u x : ℝ) (c : Unit) (i : Bool) :
    PhaseDrag.heat ((state u x).u c) (flux.k c) i = x^2 := by
  cases i <;> simp [PhaseDrag.heat,PhaseDrag.dist2,flux,state,orient,Fintype.sum_bool] <;> ring

theorem no_energy (u x : ℝ) (c : Unit) (i : Bool) :
    energyRate (state u x) flux c i + closed.E c i = 0 := by
  have ha := acceleration u x c i ()
  simp [momentumRate,net,closed] at ha
  rw [energyRate,heating]
  simp only [PhaseAffine.dot]
  simp [net,ha,PhaseDrag.lap,closed,show flux.h c = fun _ _ => 0 from rfl]
  cases i <;> simp [orient,state] <;> ring

theorem input (s u x : ℝ) : power scheme s (state u x) = 2*x^2 := by
  change OpenFV.source (state u x) flux closed = _
  simp [OpenFV.source,drag,heating,pressure,dissipation,OpenFV.boundary,OpenFV.push,
    closed,Fintype.sum_bool]

theorem energy (u x : ℝ) : internal (state u x) = 2 + u^2 - x^2 := by
  simp [internal,total,kinetic,state,orient,Fintype.sum_bool]
  ring

theorem step_work (u h x y : ℝ) :
    OpenFV.residualWork (state u x) (state u y) flux closed h = -2*y*residual h x y := by
  simp only [OpenFV.residualWork,OpenFV.energyResidual,OpenFV.massResidual,
    OpenFV.momentumResidual,no_mass,no_energy,acceleration,PhaseAffine.dot]
  simp [state,orient,Fintype.sum_bool,residual]
  ring

theorem exact_iff (u h x y : ℝ) :
    OpenFV.Exact (state u x) (state u y) flux closed h ↔ residual h x y = 0 := by
  constructor
  · intro he
    have p := he.momentum () true ()
    rw [OpenFV.momentumResidual,acceleration] at p
    simp only [state,orient,if_true,one_mul] at p
    unfold residual
    linarith only [p]
  intro hr
  refine ⟨fun c i => ?_,fun c i j => ?_,fun c i => ?_⟩
  · simp [OpenFV.massResidual,no_mass,state]
  · rw [OpenFV.momentumResidual,acceleration]
    change 1*(orient i*y) - 1*(orient i*x) - h * -(orient i*y) = 0
    unfold residual at hr
    linear_combination orient i * hr
  rw [OpenFV.energyResidual,no_energy,mul_zero,sub_zero]
  exact sub_self _

end Kasumi.Impact.Relax
#print axioms Kasumi.Impact.Relax.physical
#print axioms Kasumi.Impact.Relax.resistance
#print axioms Kasumi.Impact.Relax.exchange
#print axioms Kasumi.Impact.Relax.no_mass
#print axioms Kasumi.Impact.Relax.acceleration
#print axioms Kasumi.Impact.Relax.heating
#print axioms Kasumi.Impact.Relax.no_energy
#print axioms Kasumi.Impact.Relax.input
#print axioms Kasumi.Impact.Relax.energy
#print axioms Kasumi.Impact.Relax.step_work
#print axioms Kasumi.Impact.Relax.exact_iff
