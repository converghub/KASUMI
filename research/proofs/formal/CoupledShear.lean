import CoupledBulk

/-! Exact spatially global simple shear in two superposed phases. The
viscosities vary across experiments, with fixed sum. Thermodynamic data
are positive on the forward half-space. No finite total energy on all of
space or prescribed boundary conditions are required. -/
noncomputable section
namespace Kasumi.Coupled.Shear
open Finset

def stiffness (s : Bool) : ℝ := if s then 1 else 0

def body (s : Bool) (μ : ℝ) : Body where
  ρ := fun _ => 1
  e := fun x => 1 + μ * x 0
  p := fun _ => 1
  θ := fun x => 1 + μ * x 0
  v := fun x i => if i = 0 then x 2 else 0
  F := fun x => shearMap (x 0)
  q := fun _ => 0
  W := greenEnergy (stiffness s)
  P := greenGradient (stiffness s)
  μ := fun _ => μ
  ζ := fun _ => 0
  solid := s

variable (s : Bool) (μ : ℝ) (z : X)

theorem gradient : grad (body s μ) z = shearGrad := by
  funext i j
  by_cases hi : i = 0
  · simp only [grad,body,hi,if_true,dx,(hasFDerivAt_apply (𝕜:=ℝ) (2 : Slot) z).fderiv,
      ContinuousLinearMap.proj_apply]
    fin_cases j <;> simp +decide [basis,Pi.single_apply,shearGrad]
  · simp [grad,body,hi,dx,shearGrad]

theorem vorticity :
    grad (body s μ) z 1 0 - grad (body s μ) z 0 1 = -1 := by
  norm_num [gradient,shearGrad]

theorem dissipates : viscosity (body s μ) z = μ := by
  unfold viscosity
  rw [gradient]
  simp +decide [body,diss,sym,shearGrad,Fin.sum_univ_three]
  ring

theorem compression_zero : reversible (body s μ) z = 0 := by
  unfold reversible
  rw [gradient]
  simp only [trace,Fin.sum_univ_three]
  simp +decide [shearGrad]

theorem smooth :
    Regular (body s μ) z := by
  have hv (i : Axis) : DifferentiableAt ℝ (fun x => (body s μ).v x i) z := by
    by_cases hi : i = 0 <;> simp only [body,hi,if_true,if_false] <;> fun_prop
  have hf (i j : Axis) : DifferentiableAt ℝ (fun x => (body s μ).F x i j) z := by
    simp only [body,shearMap]
    fun_prop
  have hm (k : Slot) : DifferentiableAt ℝ (mass (body s μ) k) z := by
    induction k using Fin.cases with
    | zero => exact differentiableAt_const (𝕜:=ℝ) (x:=z) (1 * 1 : ℝ)
    | succ j => exact (hv j).const_mul 1
  have hs (i j : Axis) : DifferentiableAt ℝ (fun x => stress (body s μ) x i j) z := by
    clear hm
    simp only [stress,gradient]
    simp only [body,elastic,greenGradient,stretch,green,gram,shearMap]
    fun_prop
  have hp (i : Axis) (k : Slot) : DifferentiableAt ℝ (momentum (body s μ) i k) z := by
    refine ((hm k).mul (hv i)).sub ?_
    induction k using Fin.cases with
    | zero => exact differentiableAt_const (0 : ℝ)
    | succ j => exact hs i j
  have hu (k : Slot) : DifferentiableAt ℝ (thermal (body s μ) k) z := by
    have he : DifferentiableAt ℝ (fun x => (body s μ).e x) z := by
      simp only [body]
      fun_prop
    refine ((hm k).mul he).add ?_
    induction k using Fin.cases with
    | zero => exact differentiableAt_const (0 : ℝ)
    | succ _ => exact differentiableAt_const (0 : ℝ)
  refine ⟨potential_green _,hv,hf,hm,hp,hu,?_⟩
  have hw : DifferentiableAt ℝ (fun x => (body s μ).W ((body s μ).F x)) z := by
    simp only [body,shear_energy]
    fun_prop
  have hk : DifferentiableAt ℝ (kinetic (body s μ)) z := by
    unfold kinetic
    simp only [div_eq_mul_inv]
    apply DifferentiableAt.mul_const
    exact DifferentiableAt.sum fun i _ => (hv i).pow 2
  exact fun k => ((hu k).add ((hm k).mul (hw.sub hk))).add
    (DifferentiableAt.sum fun i _ => (hp i k).mul (hv i))

theorem unchanged {g : Scalar} {x : X} {k : Slot} (hg : DifferentiableAt ℝ g x)
    (h : ∀ a, g (ray k x a) = g x) : dx k g x = 0 := by
  have h' := along hg k
  simp_rw [h] at h'
  exact h'.unique (hasDerivAt_const _ _)

theorem continuity : divergence (mass (body s μ)) z = 0 := by
  refine sum_eq_zero fun k _ => unchanged ((smooth s μ z).m k) ?_
  intro a
  induction k using Fin.cases with
  | zero => rfl
  | succ j =>
    simp only [mass,Fin.cases_succ]
    fin_cases j <;> simp +decide [body,ray,basis,Pi.single_apply]

theorem impulse (i : Axis) : divergence (momentum (body s μ) i) z = 0 := by
  refine sum_eq_zero fun k _ => unchanged ((smooth s μ z).p i k) ?_
  intro a
  induction k using Fin.cases with
  | zero => simp +decide [momentum,mass,traction,body,ray,basis,Pi.single_apply]
  | succ j =>
    simp only [momentum,mass,traction,Fin.cases_succ,stress,gradient]
    fin_cases j <;> simp +decide [body,ray,basis,Pi.single_apply]

theorem thermal_rate : divergence (thermal (body s μ)) z = μ := by
  unfold divergence
  rw [Fin.sum_univ_succ]
  have hs (j : Axis) : dx j.succ (thermal (body s μ) j.succ) z = 0 := by
    refine unchanged ((smooth s μ z).u _) ?_
    intro a
    simp only [thermal,mass,Fin.cases_succ]
    fin_cases j <;> simp +decide [body,ray,basis,Pi.single_apply]
  simp only [hs,sum_const_zero,add_zero]
  apply (along ((smooth s μ z).u 0) 0).unique
  simpa [thermal,mass,body,ray,basis] using
    ((((hasDerivAt_id' (0 : ℝ)).const_add (z 0)).const_mul μ).const_add 1)

theorem kinematics (i j : Axis) : advect (body s μ) z i j =
    (body s μ).ρ z * stretch (grad (body s μ) z) ((body s μ).F z) i j := by
  have hs (k : Axis) : dF (body s μ) k.succ z i j = 0 := by
    refine unchanged ((smooth s μ z).deform i j) ?_
    intro a
    simp [body,ray,basis,Pi.single_apply]
  have ht : dF (body s μ) 0 z i j = stretch shearGrad (shearMap (z 0)) i j := by
    apply (along ((smooth s μ z).deform i j) 0).unique
    simpa [body,ray,basis] using
      (shear_path (z 0 + (0 : ℝ)) i j).comp (0 : ℝ)
        ((hasDerivAt_id' 0).const_add (z 0))
  unfold advect
  rw [Fin.sum_univ_succ,gradient,ht]
  simp only [hs,mul_zero,sum_const_zero,add_zero]
  simp [mass,body]

theorem equations (hμ : 0 ≤ μ) : Equations (body s μ) z 0 0 := by
  refine ⟨smooth s μ z,one_pos,hμ,le_rfl,continuity s μ z,?_,?_,kinematics s μ z⟩
  · intro i
    simp [impulse]
  · have h := residual (smooth s μ z) 0 0
    simp [thermal_rate,compression_zero,dissipates,defect,continuity,impulse,kinematics,
      contract] at h
    exact h

def split (B u : ℝ) (i : Bool) := if i then B-u else u
def family (B u : ℝ) : Mixture Bool where
  phase := fun i => body i (split B u i)
  resistance := fun _ _ _ => 1
  exchange := fun _ _ _ => 0

variable {B u : ℝ}
theorem split_nonneg (h : u ∈ Set.Icc 0 B) (i : Bool) : 0 ≤ split B u i :=
  ite_nonneg (sub_nonneg.mpr h.2) h.1

theorem solution (h : u ∈ Set.Icc 0 B) : System (family B u) z := by
  have r (i : Bool) : resistance (family B u) z i = 0 := by
    funext j
    simp [resistance,PhaseDrag.force,PhaseDrag.lap,velocities,family,body]
  have e (i : Bool) : energySource (family B u) z i = 0 := by
    simp [energySource,PhaseDrag.lap,PhaseDrag.sq,velocities,family,body]
  refine ⟨⟨fun _ _ => rfl,fun _ _ => zero_le_one⟩,
    ⟨fun _ _ => rfl,fun _ _ => le_rfl⟩,?_⟩
  intro i
  rw [r,e]
  exact equations i _ z (split_nonneg h i)

theorem physical (h : u ∈ Set.Icc 0 B) (ht : 0 ≤ z 0) (i : Bool) :
    0 < ((family B u).phase i).θ z ∧ jac (((family B u).phase i).F z) = 1 := by
  exact ⟨add_pos_of_pos_of_nonneg one_pos (mul_nonneg (split_nonneg h i) ht),
    shear_volume _⟩

theorem stored (B u : ℝ) (ht : z 0 ≠ 0) :
    let b := (family B u).phase true
    0 < b.W (b.F z) := shear_energy_pos one_pos ht

theorem rates (B u : ℝ) :
    loss (family B u) false z = u ∧ loss (family B u) true z = B-u ∧
    drag (family B u) z = 0 ∧ compression (family B u) z = 0 := by
  simp only [loss,compression,Fintype.sum_bool,family,dissipates,compression_zero]
  simp [drag,PhaseDrag.heat,PhaseDrag.dist2,velocities,family,body,split]

def jointImpulse (m : Mixture Bool) (i : Axis) : Current :=
  fun k x => ∑ a, momentum (m.phase a) i k x
def jointTotal (m : Mixture Bool) : Current :=
  fun k x => ∑ a, total (m.phase a) k x

theorem same_momentum (B u v : ℝ) :
    jointImpulse (family B u) = jointImpulse (family B v) := by
  funext i k x
  simp only [jointImpulse,Fintype.sum_bool,momentum,mass,traction,family]
  induction k using Fin.cases with
  | zero => rfl
  | succ j =>
    simp only [Fin.cases_succ,stress,gradient]
    simp [body,split]
    ring

theorem same_thermal (B u v : ℝ) :
    current (family B u) = current (family B v) := by
  funext k x
  simp [current,Fintype.sum_bool,family,thermal,mass,body,split]
  ring

theorem same_total (B u v : ℝ) :
    jointTotal (family B u) = jointTotal (family B v) := by
  have rewrite_total (w : ℝ) (k : Slot) (x : X) :
      jointTotal (family B w) k x =
        current (family B w) k x +
        (∑ i, mass (body i 0) k x * ((body i 0).W ((body i 0).F x) - kinetic (body i 0) x)) +
        ∑ i, jointImpulse (family B w) i k x * (body false 0).v x i := by
    simp only [jointTotal,total,sum_add_distrib,current,jointImpulse,sum_mul]
    rw [sum_comm (f:=fun a i => momentum ((family B w).phase a) i k x *
      ((family B w).phase a).v x i)]
    rfl
  funext k x
  rw [rewrite_total,rewrite_total,same_thermal B u v,same_momentum B u v]

/-- The complete aggregate energy, heat and momentum currents, resolved
mass currents, velocities, deformations, pressures and conductive fluxes
at all points, and resolved initial temperatures and thermal energies. -/
structure Observation where
  impulse : Axis → Current
  energy : Current
  heat : Current
  masses : Bool → Current
  velocities : Bool → X → Vec
  deformation : Bool → X → Mat
  pressures : Bool → Scalar
  conductive : Bool → X → Vec
  initial : Bool → {x : X // x 0 = 0} → ℝ × ℝ

def observe (m : Mixture Bool) : Observation where
  impulse := jointImpulse m
  energy := jointTotal m
  heat := current m
  masses := fun i => mass (m.phase i)
  velocities := fun i => (m.phase i).v
  deformation := fun i => (m.phase i).F
  pressures := fun i => (m.phase i).p
  conductive := fun i => (m.phase i).q
  initial := fun i x => ((m.phase i).θ x.val,(m.phase i).e x.val)

theorem indistinguishable (B u v : ℝ) :
    observe (family B u) = observe (family B v) := by
  unfold observe
  rw [same_momentum B u v,same_total B u v,same_thermal B u v]
  congr 1
  funext i x
  simp [family,body,x.property]

theorem measured_sum (h : u ∈ Set.Icc 0 B) :
    divergence (observe (family B u)).heat z = B := by
  obtain ⟨hf,hs,hd,hc⟩ := rates z B u
  change divergence (current (family B u)) z = B
  rw [(mixture_rate (solution z h)).1,hf,hs,hd,hc]
  ring

theorem same_data_different_rates (hB : 0 < B) :
    ∃ m n : Mixture Bool, (∀ x, System m x ∧ System n x) ∧ observe m = observe n ∧
      ∀ x, loss m false x = 0 ∧ loss m true x = B ∧
        loss n false x = B ∧ loss n true x = 0 := by
  refine ⟨family B 0,family B B,fun x =>
    ⟨solution x ⟨le_rfl,hB.le⟩,solution x ⟨hB.le,le_rfl⟩⟩,
    indistinguishable _ _ _,fun x => ?_⟩
  simp only [(rates x B 0).1,(rates x B 0).2.1,(rates x B B).1,(rates x B B).2.1,
    sub_self,sub_zero,and_self]

/-- One estimator works for all B, including zero, without receiving B.
The error guarantee is pointwise on this family of exact solutions. -/
def halves (o : Observation) (_ : Bool) (x : X) := divergence o.heat x / 2

theorem halves_error (h : u ∈ Set.Icc 0 B) (i : Bool) :
    |halves (observe (family B u)) i z - loss (family B u) i z| ≤ B/2 := by
  rw [halves,measured_sum z h,abs_le]
  cases i <;> simp only [(rates z B u).1,(rates z B u).2.1] <;>
    constructor <;> linarith only [h.1,h.2]

theorem minimax (hB : 0 ≤ B) (r : ℝ) :
    (∃ est : Observation → Bool → Scalar, ∀ w ∈ Set.Icc 0 B, ∀ i,
      |est (observe (family B w)) i z - loss (family B w) i z| ≤ r) ↔ B/2 ≤ r := by
  constructor
  · rintro ⟨est,h⟩
    have h₀ := h 0 ⟨le_rfl,hB⟩ false
    have h₁ := h B ⟨hB,le_rfl⟩ false
    rw [(rates z B 0).1,indistinguishable B 0 B,abs_le] at h₀
    rw [(rates z B B).1,abs_le] at h₁
    linarith only [h₀.2,h₁.1]
  · exact fun hr => ⟨halves,fun _ h i => (halves_error z h i).trans hr⟩

theorem one_sample (h : u ∈ Set.Icc 0 B) (ht : 0 < z 0) :
    let m := family B u
    let y := ((m.phase false).θ z - 1) / z 0
    y = loss m false z ∧ divergence (observe m).heat z - y = loss m true z := by
  dsimp only
  rw [measured_sum z h,(rates z B u).1,(rates z B u).2.1]
  simp [family,body,split,ht.ne']

/-- y is a single phase-resolved fluid temperature at z. -/
def compatible (B u δ y : ℝ) : Prop :=
  u ∈ Set.Icc 0 B ∧ |y - ((family B u).phase false).θ z| ≤ δ

def lo (δ y : ℝ) := max 0 ((y-δ-1) / z 0)
def hi (B δ y : ℝ) := min B ((y+δ-1) / z 0)

theorem sample_interval (ht : 0 < z 0) (B u δ y : ℝ) :
    compatible z B u δ y ↔ lo z δ y ≤ u ∧ u ≤ hi z B δ y := by
  simp only [compatible,family,body,split,Bool.false_eq_true,if_false,Set.mem_Icc,
    abs_le,lo,hi,max_le_iff,le_min_iff,div_le_iff₀ ht,le_div_iff₀ ht]
  constructor <;> rintro ⟨⟨a,b⟩,c,d⟩ <;> exact ⟨⟨a,by linarith⟩,by linarith,by linarith⟩

def midpoint (δ y : ℝ) (o : Observation) (i : Bool) :=
  let S := divergence o.heat z
  split S ((lo z δ y + hi z S δ y) / 2) i

theorem midpoint_ok {δ y : ℝ} (ht : 0 < z 0) (h : compatible z B u δ y) :
    let m := family B u
    let a := midpoint z δ y (observe m)
    compatible z B (a false) δ y ∧ a false + a true = B ∧
    ∀ i, |a i - loss m i z| ≤ min (B/2) (δ / z 0) := by
  have e := (sample_interval z ht B u δ y).mp h
  have hl : 0 ≤ lo z δ y := le_max_left _ _
  have hu : hi z B δ y ≤ B := min_le_left _ _
  have hd : hi z B δ y - lo z δ y ≤ δ / z 0 + δ / z 0 := by
    have a : (y - δ - 1) / z 0 ≤ lo z δ y := le_max_right _ _
    have b : hi z B δ y ≤ (y + δ - 1) / z 0 := min_le_right _ _
    calc
      _ ≤ (y + δ - 1) / z 0 - (y - δ - 1) / z 0 := sub_le_sub b a
      _ = _ := by ring
  dsimp only [midpoint]
  rw [measured_sum z h.1]
  simp only [split,Bool.false_eq_true,if_false,if_true,sample_interval z ht]
  refine ⟨⟨by linarith,by linarith⟩,by ring,?_⟩
  intro i
  cases i <;> simp only [(rates z B u).1,(rates z B u).2.1,le_min_iff,abs_le,
    Bool.false_eq_true,if_false,if_true] <;> constructor <;> constructor <;> linarith

theorem noisy_minimax (ht : 0 < z 0) (hB : 0 ≤ B) {δ : ℝ} (hδ : 0 ≤ δ) (r : ℝ) :
    (∃ est : ℝ → Observation → Bool → ℝ, ∀ w y, compatible z B w δ y → ∀ i,
      |est y (observe (family B w)) i - loss (family B w) i z| ≤ r) ↔
      min (B/2) (δ / z 0) ≤ r := by
  constructor
  · rintro ⟨est,h⟩
    let d := min (B/2) (δ / z 0)
    have a : 0 ≤ d := le_min (by linarith) (div_nonneg hδ ht.le)
    have b : d ≤ B/2 := min_le_left _ _
    have c : d * z 0 ≤ δ := (le_div_iff₀ ht).mp (min_le_right _ _)
    have e : 0 ≤ d * z 0 := mul_nonneg a ht.le
    have left : compatible z B 0 δ (1 + d * z 0) := by
      refine ⟨⟨le_rfl,hB⟩,?_⟩
      simp only [family,body,split,Bool.false_eq_true,if_false,abs_le]
      constructor <;> linarith
    have right : compatible z B (2*d) δ (1 + d * z 0) := by
      refine ⟨⟨by linarith,by linarith⟩,?_⟩
      simp only [family,body,split,Bool.false_eq_true,if_false,abs_le]
      constructor <;> linarith
    have h₀ := h _ _ left false
    have h₁ := h _ _ right false
    rw [(rates z B 0).1,indistinguishable B 0 (2*d),abs_le] at h₀
    rw [(rates z B (2*d)).1,abs_le] at h₁
    change d ≤ r
    linarith only [h₀.2,h₁.1]
  · exact fun hr => ⟨midpoint z δ,fun _ _ h i =>
      ((midpoint_ok z ht h).2.2 i).trans hr⟩

end Kasumi.Coupled.Shear
#print axioms Kasumi.Coupled.Shear.gradient
#print axioms Kasumi.Coupled.Shear.vorticity
#print axioms Kasumi.Coupled.Shear.dissipates
#print axioms Kasumi.Coupled.Shear.compression_zero
#print axioms Kasumi.Coupled.Shear.smooth
#print axioms Kasumi.Coupled.Shear.unchanged
#print axioms Kasumi.Coupled.Shear.continuity
#print axioms Kasumi.Coupled.Shear.impulse
#print axioms Kasumi.Coupled.Shear.thermal_rate
#print axioms Kasumi.Coupled.Shear.kinematics
#print axioms Kasumi.Coupled.Shear.equations
#print axioms Kasumi.Coupled.Shear.split_nonneg
#print axioms Kasumi.Coupled.Shear.solution
#print axioms Kasumi.Coupled.Shear.physical
#print axioms Kasumi.Coupled.Shear.stored
#print axioms Kasumi.Coupled.Shear.rates
#print axioms Kasumi.Coupled.Shear.same_momentum
#print axioms Kasumi.Coupled.Shear.same_thermal
#print axioms Kasumi.Coupled.Shear.same_total
#print axioms Kasumi.Coupled.Shear.indistinguishable
#print axioms Kasumi.Coupled.Shear.measured_sum
#print axioms Kasumi.Coupled.Shear.same_data_different_rates
#print axioms Kasumi.Coupled.Shear.halves_error
#print axioms Kasumi.Coupled.Shear.minimax
#print axioms Kasumi.Coupled.Shear.one_sample
#print axioms Kasumi.Coupled.Shear.sample_interval
#print axioms Kasumi.Coupled.Shear.midpoint_ok
#print axioms Kasumi.Coupled.Shear.noisy_minimax
