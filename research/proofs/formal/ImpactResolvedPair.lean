import ImpactResolvedCases
import ImpactAtlasPlane
import ImpactInterfaceUniform

/-! A stationary shock. The same traces, including the same internal
energies and one calibrated temperature, fit two different stiffened
gases under the original front law. The two-sided temperature condition
distinguishes them. -/
noncomputable section
namespace Kasumi.Impact.Atlas.Resolved
open Coupled PhaseAffine Flow Control
open StiffPhase (EOS)

def axialVector (u : ℝ) : Vec := fun i => if i = 0 then u else 0
def axis : Vec := axialVector 1
def wall : Graph := plane 1 0

theorem wall_frame (x : X) : Frame wall x axis 0 1 := by
  refine ⟨one_pos,?_,fun j => ?_,?_⟩
  · norm_num [axialVector,dot,Fin.sum_univ_three,axis]
  · fin_cases j <;> simp +decide [axialVector,space,wall,level_plane,axis]
  norm_num [speed,wall,level_plane]

def stationary (ρ e θ p u : ℝ) : Body :=
  Interface.homogeneous ρ e θ p (axialVector u) eye (fun _ => 0) (fun _ _ _ => 0) false

def ahead : Body := stationary 1 4 1 1 3
def behind : Body := stationary (3/2) (29/6) (8/3) 4 2

def cubic : EOS := ⟨3,0,7/2,1/2,by norm_num,by norm_num,by norm_num⟩
def quadratic : EOS := ⟨2,5/4,1/2,9/4,by norm_num,by norm_num,by norm_num⟩

def low (g : EOS) : NormalTrace.State Axis :=
  ⟨1,1+g.pInf,axialVector 3,one_pos,add_pos_of_pos_of_nonneg one_pos g.stiff⟩

def high (g : EOS) : NormalTrace.State Axis :=
  ⟨3/2,4+g.pInf,axialVector 2,by norm_num,add_pos_of_pos_of_nonneg (by norm_num) g.stiff⟩

def SameEnergy (g : EOS) := FrontHeat.U g (low g) = 4 ∧ FrontHeat.U g (high g) = 29/4

theorem cubic_energy : SameEnergy cubic := by
  norm_num [SameEnergy,FrontHeat.U,low,high,cubic]

theorem quadratic_energy : SameEnergy quadratic := by
  norm_num [SameEnergy,FrontHeat.U,low,high,quadratic]

theorem temperature_test (x : X) :
    Temperature cubic ahead x ∧ Temperature quadratic ahead x ∧
      Temperature cubic behind x ∧ ¬ Temperature quadratic behind x := by
  norm_num [Temperature,ahead,behind,stationary,Interface.homogeneous,cubic,quadratic]

variable {g : EOS}

theorem gas_pair (h : SameEnergy g) (x : X) :
    Interface.Gas g ahead x (low g) axis ∧ Interface.Gas g behind x (high g) axis := by
  constructor
  · apply Interface.toGas
    refine ⟨rfl,rfl,rfl,?_,?_,rfl,fun i j => ?_,rfl⟩
    · simp [ahead,stationary,Interface.homogeneous,FrontHeat.p,low]
    · norm_num [h.1,ahead,stationary,Interface.homogeneous]
    simp [ahead,stationary,Interface.homogeneous_stress,elastic]
    rfl
  apply Interface.toGas
  refine ⟨rfl,rfl,rfl,?_,?_,rfl,fun i j => ?_,rfl⟩
  · simp [behind,stationary,Interface.homogeneous,FrontHeat.p,high]
  · norm_num [h.2,behind,stationary,Interface.homogeneous]
  simp [behind,stationary,Interface.homogeneous_stress,elastic]
  rfl

theorem pair_admissible (h : SameEnergy g) :
    FrontHeat.Admissible g axis 0 (low g) (high g) := by
  have hel : FrontHeat.E g (low g) = 17/2 := by
    rw [FrontHeat.E,h.1]
    norm_num [axialVector,low,Fin.sum_univ_three]
  have her : FrontHeat.E g (high g) = 41/4 := by
    rw [FrontHeat.E,h.2]
    norm_num [axialVector,high,Fin.sum_univ_three]
  refine ⟨⟨?_,fun i => ?_,?_⟩,?_,Or.inl ⟨?_,?_⟩⟩
  · norm_num [axialVector,NormalTrace.j,NormalTrace.u,axis,low,high,Fin.sum_univ_three]
  · fin_cases i <;>
      norm_num [axialVector,NormalTrace.j,NormalTrace.u,axis,low,high,Fin.sum_univ_three,FrontHeat.p]
  · rw [hel,her]
    norm_num [axialVector,NormalTrace.u,axis,low,high,Fin.sum_univ_three,FrontHeat.p]
  · norm_num [axialVector,axis,Fin.sum_univ_three]
  · simp [low,high]
  norm_num [axialVector,NormalTrace.j,NormalTrace.u,axis,low,Fin.sum_univ_three]

def pairRates (g : EOS) : Rates :=
  physical 1 (FrontHeat.revBoth g axis 0 (low g) (high g))
    (FrontHeat.shockBoth g axis 0 (low g) (high g)) 0 0 0

theorem pair_label (h : SameEnergy g) (x : X) (u : Interface.Caloric) :
    GivenEOS (known g u) wall x ahead behind (pairRates g) :=
  .front (wall_frame x) (gas_pair h x).1 (gas_pair h x).2
    (Or.inl (pair_admissible h)) (fun _ => rfl)

theorem pair_joint (h : SameEnergy g) (x : X) :
    Joint wall x ahead behind (pairRates g) :=
  .moving (wall_frame x) (.front (gas_pair h x).1 (gas_pair h x).2
    (Or.inl (pair_admissible h)))

theorem pair_heat (h : SameEnergy g) (k : ℕ) (he : g.γ = k) :
    (pairRates g).shock =
      3 * ((4 + g.pInf - (1+g.pInf) * (3/2)^k) / ((g.γ-1) * (3/2))) := by
  have hp : (low g).p < (high g).p := by simp [low,high]
  have ht := excess_exact (gas_pair h 0).1 (gas_pair h 0).2 (pair_admissible h) hp
  have hu : Real.exp (Real.log (1+g.pInf) + g.γ * Real.log (3/2)) =
      (1+g.pInf) * (3/2)^k := by
    rw [Real.exp_add,Real.exp_log (add_pos_of_pos_of_nonneg one_pos g.stiff),
      he,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 3/2)]
  rw [pairRates,physical,FrontHeat.shockBoth,if_pos hp.le,ht,one_mul]
  have hj : NormalTrace.j axis 0 (low g) = 3 := by
    norm_num [axialVector,NormalTrace.j,NormalTrace.u,axis,low,Fin.sum_univ_three]
  simp only [hj,excess,ahead,behind,stationary,Interface.homogeneous,
    Real.log_one,mul_zero,sub_zero,hu,one_mul]

theorem pair_ambiguity :
    (pairRates cubic).shock = 5/8 ∧ (pairRates quadratic).shock = 3/8 ∧
    (pairRates cubic).work = 15/8 ∧ (pairRates quadratic).work = 17/8 := by
  have hc : (pairRates cubic).shock = 5/8 := by
    rw [pair_heat cubic_energy 3 (by norm_num [cubic])]
    norm_num [cubic]
  have hq : (pairRates quadratic).shock = 3/8 := by
    rw [pair_heat quadratic_energy 2 (by norm_num [quadratic])]
    norm_num [quadratic]
  have hw (k : EOS) (hk : SameEnergy k) : (pairRates k).work + (pairRates k).shock = 5/2 := by
    have t := (joint_transfer (pair_joint hk 0)).1.heat
    have hz : (pairRates k).slip = 0 := by simp [pairRates,physical]
    rw [hz,add_zero,transfer,row,row,Flow.through,Flow.through,wall,plane_work,plane_work] at t
    rw [←t]
    change (3/2:ℝ) * 2 * (29/6) + 0 - (1*3*4+0) = 5/2
    norm_num
  refine ⟨hc,hq,?_,?_⟩
  · linarith only [hc,hw cubic cubic_energy]
  linarith only [hq,hw quadratic quadratic_energy]

end Kasumi.Impact.Atlas.Resolved
#print axioms Kasumi.Impact.Atlas.Resolved.wall_frame
#print axioms Kasumi.Impact.Atlas.Resolved.cubic_energy
#print axioms Kasumi.Impact.Atlas.Resolved.quadratic_energy
#print axioms Kasumi.Impact.Atlas.Resolved.temperature_test
#print axioms Kasumi.Impact.Atlas.Resolved.gas_pair
#print axioms Kasumi.Impact.Atlas.Resolved.pair_admissible
#print axioms Kasumi.Impact.Atlas.Resolved.pair_label
#print axioms Kasumi.Impact.Atlas.Resolved.pair_joint
#print axioms Kasumi.Impact.Atlas.Resolved.pair_heat
#print axioms Kasumi.Impact.Atlas.Resolved.pair_ambiguity
