import CoupledSlip

/-! A simultaneous permutation of spatial and material axes conjugates
F, leaves the dissipation invariant and preserves the bulk equations.
The application uses a conducting shear layer with normal e₁. -/
noncomputable section
namespace Kasumi.Coupled.Turn
open Finset PhaseAffine

variable (σ : Equiv.Perm Axis)

def slots : Equiv.Perm Slot where
  toFun := Fin.cases 0 (fun i => (σ i).succ)
  invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
  left_inv := by intro i; cases i using Fin.cases <;> simp
  right_inv := by intro i; cases i using Fin.cases <;> simp

def old (z : X) : X := fun k => z ((slots σ).symm k)
def perm (G : Mat) : Mat := fun i a => G (σ i) (σ a)
def orient (b : Body) : Body where
  ρ := b.ρ ∘ old σ
  p := b.p ∘ old σ
  e := b.e ∘ old σ
  θ := b.θ ∘ old σ
  μ := b.μ ∘ old σ
  ζ := b.ζ ∘ old σ
  F := fun z => perm σ (b.F (old σ z))
  v := fun z i => b.v (old σ z) (σ i)
  q := fun z i => b.q (old σ z) (σ i)
  W := b.W ∘ perm σ.symm
  P := perm σ ∘ b.P ∘ perm σ.symm
  solid := b.solid

theorem slot_spatial (i : Axis) : slots σ i.succ = (σ i).succ := by simp [slots]

theorem perm_inverse (G : Mat) : perm σ.symm (perm σ G) = G := by
  ext
  simp [perm]

theorem jac_eq (F : Mat) : jac (perm σ F) = jac F :=
  Matrix.det_submatrix_equiv_self σ (Matrix.of F)

theorem contract_eq (G B : Mat) : contract (perm σ G) B = contract G (perm σ.symm B) := by
  unfold contract
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← Equiv.sum_comp σ]
  simp [perm]

theorem potential {W : Mat → ℝ} {P : Mat → Mat} (h : Potential W P) :
    Potential (W ∘ perm σ.symm) (perm σ ∘ P ∘ perm σ.symm) := by
  intro F t B hF
  simp only [Function.comp_apply,contract_eq]
  exact h (fun s => perm σ.symm (F s)) t (perm σ.symm B)
    (fun i j => hF (σ.symm i) (σ.symm j))

theorem stretch_eq (G F : Mat) : stretch (perm σ G) (perm σ F) = perm σ (stretch G F) := by
  funext i j
  exact Equiv.sum_comp σ (fun k => G (σ i) k * F k (σ j))

theorem elastic_eq (P F : Mat) : elastic (perm σ P) (perm σ F) = perm σ (elastic P F) := by
  funext i j
  exact Equiv.sum_comp σ (fun k => P (σ i) k * F (σ j) k)

theorem trace_eq (G : Mat) : trace (perm σ G) = trace G :=
  Equiv.sum_comp σ (fun i => G i i)

theorem diss_eq (μ ζ : ℝ) (G : Mat) : diss μ ζ (perm σ G) = diss μ ζ G := by
  have e : (∑ i, ∑ j, (sym (perm σ G) i j)^2) = ∑ i, ∑ j, (sym G i j)^2 := by
    conv_rhs => rw [← Equiv.sum_comp σ]
    exact sum_congr rfl fun i _ => Equiv.sum_comp σ (fun k => sym G (σ i) k ^ 2)
  rw [diss,trace_eq,e]
  rfl

variable (z : X)

theorem old_diff : DifferentiableAt ℝ (old σ) z :=
  differentiableAt_pi.mpr fun _ => differentiableAt_apply _ _

theorem old_ray (k : Slot) (s : ℝ) :
    old σ (ray k z s) = ray (slots σ k) (old σ z) s := by
  ext i
  simp [old,ray,basis,Pi.single_apply,Equiv.symm_apply_eq]

theorem derivative {f : Scalar} (h : DifferentiableAt ℝ f (old σ z)) (k : Slot) :
    dx k (f ∘ old σ) z = dx (slots σ k) f (old σ z) := by
  apply (along (h.comp z (old_diff σ z)) k).unique
  simp only [Function.comp_apply,old_ray]
  exact along h _

variable {b : Body}

theorem gradient_eq (h : Regular b (old σ z)) :
    grad (orient σ b) z = perm σ (grad b (old σ z)) := by
  funext i j
  exact (derivative σ z (h.velocity (σ i)) j.succ).trans (by rw [slot_spatial]; rfl)

theorem stress_eq (h : Regular b (old σ z)) :
    stress (orient σ b) z = perm σ (stress b (old σ z)) := by
  funext i j
  rw [stress,gradient_eq σ z h,trace_eq]
  simp only [orient,Function.comp_apply,perm_inverse,elastic_eq]
  simp [perm,stress,sym,σ.injective.eq_iff]

def flow (C : Current) : Current := fun k => C (slots σ k) ∘ old σ

theorem flow_div (C : Current) (h : ∀ k, DifferentiableAt ℝ (C k) (old σ z)) :
    divergence (flow σ C) z = divergence C (old σ z) := by
  unfold divergence
  conv_rhs => rw [← Equiv.sum_comp (slots σ)]
  exact sum_congr rfl fun k _ => derivative σ z (h (slots σ k)) k

theorem mass_eq (b : Body) : mass (orient σ b) = flow σ (mass b) := by
  funext k y
  cases k using Fin.cases <;> simp [mass,orient,flow,slots]

theorem thermal_eq (b : Body) : thermal (orient σ b) = flow σ (thermal b) := by
  funext k y
  cases k using Fin.cases <;> simp [thermal,mass,orient,flow,slots]

theorem momentum_eq (h : ∀ x, Regular b x) (i : Axis) :
    momentum (orient σ b) i = flow σ (momentum b (σ i)) := by
  funext k y
  simp only [momentum,traction,stress_eq σ y (h _),mass_eq]
  cases k using Fin.cases <;> simp [flow,slots,orient,momentum,traction,perm]

theorem kinetic_eq (b : Body) : kinetic (orient σ b) z = kinetic b (old σ z) :=
  congrArg (· / 2) (Equiv.sum_comp σ fun i => (b.v (old σ z) i)^2)

theorem total_eq (h : ∀ x, Regular b x) : total (orient σ b) = flow σ (total b) := by
  funext k y
  simp only [total,thermal_eq,mass_eq,kinetic_eq,momentum_eq σ h]
  simp only [flow,
    Function.comp_apply,orient,perm_inverse]
  congr 1
  exact Equiv.sum_comp σ (fun i => momentum b i (slots σ k) (old σ y) * b.v (old σ y) i)

theorem regular (h : ∀ x, Regular b x) : Regular (orient σ b) z := by
  have a := h (old σ z)
  refine ⟨potential σ a.potential,?_,?_,?_,?_,?_,?_⟩
  · exact fun i => (a.velocity (σ i)).comp z (old_diff σ z)
  · exact fun i j => (a.deform (σ i) (σ j)).comp z (old_diff σ z)
  · rw [mass_eq]
    exact fun k => (a.m (slots σ k)).comp z (old_diff σ z)
  · intro i
    rw [momentum_eq σ h]
    exact fun k => (a.p (σ i) (slots σ k)).comp z (old_diff σ z)
  · rw [thermal_eq]
    exact fun k => (a.u (slots σ k)).comp z (old_diff σ z)
  · rw [total_eq σ h]
    exact fun k => (a.e (slots σ k)).comp z (old_diff σ z)

theorem advect_eq (h : Regular b (old σ z)) :
    advect (orient σ b) z = perm σ (advect b (old σ z)) := by
  funext i j
  rw [advect,mass_eq]
  change _ = ∑ k, mass b k (old σ z) * dF b k (old σ z) (σ i) (σ j)
  conv_rhs => rw [←Equiv.sum_comp (slots σ)]
  refine sum_congr rfl fun k _ => ?_
  exact congrArg (mass b (slots σ k) (old σ z) * ·)
    (derivative σ z (h.deform (σ i) (σ j)) k)

/-- A change of labels on every spatial and material axis. The body
has regular fields on the ambient domain and need only solve the
balance laws at the point of evaluation. -/
theorem covariance (h : ∀ x, Regular b x) {f : Vec} {s : ℝ}
    (e : Equations b (old σ z) f s) : Equations (orient σ b) z (f ∘ σ) s := by
  refine ⟨regular σ z h,e.density,e.shear,e.volume,?_,?_,?_,?_⟩
  · rw [mass_eq,flow_div σ z _ e.m,e.continuity]
  · intro i
    rw [momentum_eq σ h,flow_div σ z _ (e.p _),e.impulse]
    rfl
  · rw [total_eq σ h,flow_div σ z _ e.e,e.energy]
  · intro i j
    rw [advect_eq σ z e.toRegular,gradient_eq σ z e.toRegular]
    change _ = b.ρ _ * stretch (perm σ _) (perm σ _) _ _
    rw [stretch_eq]
    exact e.kinematics _ _

def swap : Equiv.Perm Axis := Equiv.swap 0 1

/-- Exchange the first two axes and choose the fixed temperature
profile with conductivity equal to the slip coefficient. -/
def layer (β c : ℝ) : Body := orient swap (Sliding.layer 2 β 1 c)

theorem old_one (z : X) : old swap z 2 = z 1 := rfl

theorem equations (β c : ℝ) (z : X) (h : 0 ≤ β) : Equations (layer β c) z 0 0 :=
  covariance swap z (Sliding.regular 2 β 1 c) (Sliding.equations 2 β 1 c _ h)

theorem work (β c : ℝ) (z : X) : reversible (layer β c) z = 0 := by
  rw [reversible,layer,gradient_eq swap z (Sliding.regular 2 β 1 c _),trace_eq,Sliding.gradient]
  have e : trace shearGrad = 0 := by simp +decide [trace,Fin.sum_univ_three,shearGrad]
  rw [e,mul_zero]

theorem rate (β c : ℝ) (z : X) : viscosity (layer β c) z = β := by
  rw [viscosity,layer,gradient_eq swap z (Sliding.regular 2 β 1 c _),diss_eq]
  exact Sliding.viscous_rate 2 β 1 c _

theorem positive (β c : ℝ) (z : X) (hz : |z 1| ≤ 1) (hc : c = 0 ∨ c = 1) :
    0 < (layer β c).θ z :=
  Sliding.positive_slab 2 β 1 c (old swap z) (L := 1) (by norm_num) zero_le_one le_rfl hz hc

theorem fourier (β c : ℝ) (z : X) (j : Axis) :
    (layer β c).q z j = β * (-dx j.succ (layer β c).θ z) := by
  change (Sliding.layer 2 β 1 c).q (old swap z) (swap j) =
    β * (-dx j.succ (Sliding.temperature 2 1 c ∘ old swap) z)
  rw [derivative swap z (Sliding.temp_diff 2 1 c _),slot_spatial]
  exact Sliding.conduction 2 β 1 c (old swap z) β (mul_one _).symm (swap j)

theorem volume (β c : ℝ) (z : X) : jac ((layer β c).F z) = 1 := by
  change jac (perm swap (shearMap ((old swap z) 0))) = 1
  rw [jac_eq,shear_volume]

def boundary (β c : ℝ) : Contact.Trace :=
  ⟨1,![0,c,0],2,Sliding.sigma β,![β*c,0,0]⟩

def face (β : ℝ) : Contact.Face :=
  ⟨![1,0,0],0,boundary β 0,boundary β 1,1,0,β,0⟩

theorem trace_boundary (β c : ℝ) (z : X) (hz : z 1 = 0) :
    Seam.state (layer β c) z = boundary β c := by
  have st : perm swap (Sliding.sigma β) = Sliding.sigma β := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Seam.state,layer,stress_eq swap z (Sliding.regular 2 β 1 c _),Sliding.stress_eq,st]
  simp only [orient,Sliding.layer,Sliding.temperature,Function.comp_apply,old_one,hz,
    zero_pow (by decide : 2 ≠ 0),zero_div,mul_zero,zero_add,sub_zero,add_zero,boundary]
  congr 1 <;> funext i <;> fin_cases i <;> rfl

theorem law (β : ℝ) (h : 0 ≤ β) : Contact.Law (face β) := by
  constructor <;> (try intro i; fin_cases i)
  all_goals norm_num [face,boundary,Sliding.sigma,Contact.momentum,Contact.energy,Contact.mass,
    Contact.traction,Contact.storage,Contact.rim,Contact.stretch,dot,
    Fin.sum_univ_three,Contact.last3,h]

theorem junction (β : ℝ) (z : X) (h : 0 ≤ β) (hz : z 1 = 0) :
    Seam.Joint (layer β 0) (layer β 1) z ![1,0,0] 0 0 0 β := by
  have a := Seam.Joint.surface (f := face β) (ν := ![1,0,0])
    (trace_boundary β 0 z hz) (trace_boundary β 1 z hz) rfl
      (show (0:ℝ) = dot (face β).n (face β).w by simp [dot,face]) (law β h)
  have e : Contact.slip (face β) = β := by
    simp [Contact.slip,face,boundary,Fin.sum_univ_three,Contact.last3]
  rw [e] at a
  exact a

end Kasumi.Coupled.Turn
#print axioms Kasumi.Coupled.Turn.slot_spatial
#print axioms Kasumi.Coupled.Turn.perm_inverse
#print axioms Kasumi.Coupled.Turn.jac_eq
#print axioms Kasumi.Coupled.Turn.contract_eq
#print axioms Kasumi.Coupled.Turn.potential
#print axioms Kasumi.Coupled.Turn.stretch_eq
#print axioms Kasumi.Coupled.Turn.elastic_eq
#print axioms Kasumi.Coupled.Turn.trace_eq
#print axioms Kasumi.Coupled.Turn.diss_eq
#print axioms Kasumi.Coupled.Turn.old_diff
#print axioms Kasumi.Coupled.Turn.old_ray
#print axioms Kasumi.Coupled.Turn.derivative
#print axioms Kasumi.Coupled.Turn.gradient_eq
#print axioms Kasumi.Coupled.Turn.stress_eq
#print axioms Kasumi.Coupled.Turn.flow_div
#print axioms Kasumi.Coupled.Turn.mass_eq
#print axioms Kasumi.Coupled.Turn.thermal_eq
#print axioms Kasumi.Coupled.Turn.momentum_eq
#print axioms Kasumi.Coupled.Turn.kinetic_eq
#print axioms Kasumi.Coupled.Turn.total_eq
#print axioms Kasumi.Coupled.Turn.regular
#print axioms Kasumi.Coupled.Turn.advect_eq
#print axioms Kasumi.Coupled.Turn.covariance
#print axioms Kasumi.Coupled.Turn.old_one
#print axioms Kasumi.Coupled.Turn.equations
#print axioms Kasumi.Coupled.Turn.work
#print axioms Kasumi.Coupled.Turn.rate
#print axioms Kasumi.Coupled.Turn.positive
#print axioms Kasumi.Coupled.Turn.fourier
#print axioms Kasumi.Coupled.Turn.volume
#print axioms Kasumi.Coupled.Turn.trace_boundary
#print axioms Kasumi.Coupled.Turn.law
#print axioms Kasumi.Coupled.Turn.junction
