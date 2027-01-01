import grid_midpoint_work

noncomputable section
namespace Kasumi.Grid.Mesh.Midpoint
open Finset

variable {I R : Type} [Fintype I] [Fintype R]
variable (g : Mesh I R)

/-! The homogeneous energy identity kills velocity, after which the
kinematic equation kills all displacement modes, including rigid ones.
Finite dimension then supplies a solution for every right hand side. -/

variable {h : ℝ}

theorem load_add (d v D V : Field I) :
    g.load (d+D) (v+V) = g.load d v + g.load D V := by
  funext i
  simp only [load,adj,row_add,Pi.add_apply,← sum_add_distrib]
  exact sum_congr rfl fun r _ => by ring

theorem load_smul (a : ℝ) (d v : Field I) :
    g.load (a • d) (a • v) = a • g.load d v := by
  funext i
  simp only [load,adj,row_smul,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun r _ => by ring

theorem load_mid (d v D V : Field I) :
    g.load (midpoint d D) (midpoint v V) = midpoint (g.load d v) (g.load D V) := by
  have k (a b : Field I) : midpoint a b = ((1:ℝ)/2) • (a+b) := by
    funext i
    simp only [midpoint,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    ring
  rw [k,k,k,load_smul,load_add]

def lhs (h : ℝ) : State I →ₗ[ℝ] State I where
  toFun y := (fun i => y.1 i - h*y.2 i/2,
    fun i => g.mass i * y.2 i + h * g.load y.1 y.2 i / 2)
  map_add' x y := by
    apply Prod.ext <;> funext i <;>
      simp only [Prod.fst_add,Prod.snd_add,load_add,Pi.add_apply] <;> ring
  map_smul' a x := by
    apply Prod.ext <;> funext i <;>
      simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,load_smul,Pi.smul_apply,
        smul_eq_mul] <;> ring

def rhs (h : ℝ) (f : Field I) (x : State I) : State I :=
  (fun i => x.1 i + h*x.2 i/2,
   fun i => g.mass i * x.2 i - h * g.load x.1 x.2 i / 2 + h * f i)

theorem residual_eq (h : ℝ) (f : Field I) (x y : State I) :
    g.residual h f x y = (lhs g h y).2 - (rhs g h f x).2 := by
  funext i
  simp only [residual,load_mid,lhs,rhs,LinearMap.coe_mk,AddHom.coe_mk,
    Pi.sub_apply,midpoint]
  ring

theorem step_iff (h : ℝ) (f : Field I) (x y : State I) :
    g.Step h f x y ↔ lhs g h y = rhs g h f x := by
  rw [Step,residual_eq,sub_eq_zero,Prod.ext_iff]
  refine and_congr_left fun _ => ?_
  rw [funext_iff]
  unfold Kinematic
  apply forall_congr'
  intro i
  change y.1 i - x.1 i = h * ((x.2 i + y.2 i)/2) ↔
    y.1 i - h*y.2 i/2 = x.1 i + h*x.2 i/2
  constructor <;> intro <;> linarith

theorem rhs_origin (h : ℝ) : rhs g h 0 0 = 0 := by
  apply Prod.ext <;> funext i <;> simp [rhs,load,adj,row]

theorem nonsingular (hh : 0 ≤ h) : Function.Injective (lhs g h) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro y hy
  apply homogeneous_zero g hh
  rw [step_iff,rhs_origin]
  exact hy

theorem step_unique (hh : 0 ≤ h) (f : Field I) (x : State I) :
    ∃! y, g.Step h f x y := by
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective (nonsingular g hh) (rhs g h f x)
  exact ⟨y,(step_iff _ _ _ _ _).mpr hy,fun z hz =>
    nonsingular g hh (((step_iff _ _ _ _ _).mp hz).trans hy.symm)⟩

def next (h : ℝ) (f : Field I) (x : State I) :=
  if hh : 0 ≤ h then Classical.choose (step_unique g hh f x).exists else x

def solve (h : ℝ) (f : ℕ → Field I) (x : State I) : ℕ → State I
  | 0 => x
  | n+1 => next g h (f n) (solve h f x n)

theorem solve_init (h : ℝ) (f : ℕ → Field I) (x : State I) :
    solve g h f x 0 = x := by rw [solve]

theorem solve_step (hh : 0 ≤ h) (f : ℕ → Field I) (x : State I) (n : ℕ) :
    g.Step h (f n) (solve g h f x n) (solve g h f x (n+1)) := by
  rw [solve,next,dif_pos hh]
  exact Classical.choose_spec (step_unique g hh (f n) (solve g h f x n)).exists

theorem unique_prefix (hh : 0 ≤ h) (f : ℕ → Field I) (x : State I)
    {N : ℕ} (y : ℕ → State I) (hy : y 0 = x)
    (p : ∀ n < N, g.Step h (f n) (y n) (y (n+1))) :
    ∀ n ≤ N, y n = solve g h f x n := by
  intro n hn
  induction n with
  | zero => rw [solve,hy]
  | succ n ih =>
    have a := p n hn
    rw [ih (Nat.le_of_succ_le hn)] at a
    exact (step_unique g hh (f n) _).unique a (solve_step g hh f x n)

end Kasumi.Grid.Mesh.Midpoint
end

#print axioms Kasumi.Grid.Mesh.Midpoint.load_add
#print axioms Kasumi.Grid.Mesh.Midpoint.load_smul
#print axioms Kasumi.Grid.Mesh.Midpoint.load_mid
#print axioms Kasumi.Grid.Mesh.Midpoint.residual_eq
#print axioms Kasumi.Grid.Mesh.Midpoint.step_iff
#print axioms Kasumi.Grid.Mesh.Midpoint.rhs_origin
#print axioms Kasumi.Grid.Mesh.Midpoint.nonsingular
#print axioms Kasumi.Grid.Mesh.Midpoint.step_unique
#print axioms Kasumi.Grid.Mesh.Midpoint.solve_init
#print axioms Kasumi.Grid.Mesh.Midpoint.solve_step
#print axioms Kasumi.Grid.Mesh.Midpoint.unique_prefix
