import ImpactDesignSchedule
import ImpactDesignCompensation

/-! The information model has two thermal integrals and any positive mesh with any number of sweeps. Each numerical probe returns a signed scalar. -/
noncomputable section
namespace Kasumi.Impact.Port.Design
open CompareFV FaceHeat Set
open Relax (gas decay grid be orient residual Admissible)

open Atlas.Cylinder (meshStep)
variable {T h b c z u v p r t : ℝ} {m n j k : ℕ} {x y : Heat}

structure Grid where
  m : ℕ
  n : ℕ
  j : ℕ
  layers : 0 < m
  steps : 0 < n

inductive Channel where
  | flat
  | wide
  | output (d : Grid)

def distribution (x : Heat) := x 1+x 2+x 3+x 4

def charge (t r : ℝ) : Channel → ℝ
  | .flat | .wide => t
  | .output _ => r

def response (T p : ℝ) (x : Heat) : Channel → ℝ
  | .flat => x 0 + distribution x
  | .wide => x 0 + (1+p)*distribution x
  | .output d => net (meshStep T d.n) d.n d.j*x 1-threshold d.m d.n (x 2) (x 3)

def plan (T : ℝ) : Fin 5 → Channel :=
  ![.flat,.wide,.output ⟨1,1,sweeps T,by decide,by decide⟩,
    .output ⟨1,1,0,by decide,by decide⟩,.output ⟨1,count T,last T,by decide,count_pos T⟩]

def design (T p : ℝ) (x : Heat) := response T p x ∘ plan T

def scalar (T p : ℝ) (i : Channel) : Heat →ₗ[ℝ] ℝ where
  toFun x := response T p x i
  map_add' := by
    intro x y
    cases i <;> simp only [response,distribution,threshold,Pi.add_apply] <;> ring
  map_smul' := by
    intro a x
    cases i <;> simp only [response,distribution,threshold,Pi.smul_apply,
      smul_eq_mul,RingHom.id_apply] <;> ring

def system (T p : ℝ) : Heat →ₗ[ℝ] Heat :=
  LinearMap.pi (fun i => scalar T p (plan T i))

def trial (T : ℝ) (x : Heat) :=
  tripleRead (net T 1 (sweeps T)) (cut T) (net (meshStep T (count T)) (count T) (last T))
    (U (count T)) (V (count T)) x

theorem on_design (T p : ℝ) (x : Heat) : system T p x = design T p x := rfl

theorem one_layer (T : ℝ) (n j : ℕ) (x : Heat) :
    net (meshStep T n) n j*x 1-threshold 1 n (x 2) (x 3) =
      net (meshStep T n) n j*x 1-U n*x 2-V n*x 3 := by
  norm_num [threshold,face,weight,U,V]
  ring

theorem on_trial (hT : 0 < T) (p : ℝ) (x : Heat) : side (system T p x) = trial T x := by
  have he (j : ℕ) : net (meshStep T 1) 1 j*x 1-threshold 1 1 (x 2) (x 3) =
      net T 1 j*x 1-x 3/14 := by
    rw [one_layer]
    norm_num [meshStep,U,V]
    ring
  funext i
  fin_cases i
  · exact he _
  · exact (he 0).trans (by rw [zero_sweep hT]; rfl)
  exact one_layer _ _ _ _

end Kasumi.Impact.Port.Design
#print axioms Kasumi.Impact.Port.Design.on_design
#print axioms Kasumi.Impact.Port.Design.one_layer
#print axioms Kasumi.Impact.Port.Design.on_trial
