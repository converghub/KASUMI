import grid_reconstruction
import grid_midpoint

/-! From a linked finite list of checked polynomials to all-time and per-channel guarantees. -/
noncomputable section

namespace Kasumi.Grid
open Mesh Mesh.Polynomial Mesh.History Set
variable {I R : Type} [Fintype I] [Fintype R] {g : Mesh I R}
  {h : ℝ} {m N n : ℕ} {p : State I}
/-- The initial point, step polynomials, endpoint loads and upper costs
are computed from the archive. No entry depends on an exact solution. -/
structure Program (I : Type) where
  poly : ℕ → ℕ → State I
  left : ℕ → Field I
  right : ℕ → Field I
  pay : ℕ → ℝ

namespace Program
variable (s : Program I)

def applied (h : ℝ) (i : ℕ) := affine h (s.left i) (s.right i)
def mean (i : ℕ) := midpoint (s.left i) (s.right i)
def path (h : ℝ) (m : ℕ) : Path I := fun i => curve h m (s.poly i)
def error (g : Mesh I R) (h : ℝ) (m : ℕ) : Path I :=
  fun i => perturbation g h m (s.poly i) (s.left i) (s.right i)

def thermal (g : Mesh I R) (h : ℝ) (m n : ℕ) (k : Fin 4) :=
  ∑ i ∈ Finset.range n, gram g h m (s.poly i) k

def radius (n : ℕ) := budget n 0 s.pay

structure Fits (g : Mesh I R) (h : ℝ) (m N : ℕ) (p : State I) : Prop where
  initial : s.poly 0 0 = p
  degrees : ∀ i < N, s.poly i (m+1) = 0
  link : ∀ i < N, s.poly (i+1) 0 = ∑ j ∈ Finset.range (m+1), s.poly i j
  kinematic : ∀ i < N, ∀ j ≤ m,
    (defect g h (s.poly i) (s.left i) (s.right i) j).1 = 0
  envelope : ∀ i < N, cost g h m (s.poly i) (s.left i) (s.right i) ≤ s.pay i

omit [Fintype I] in
theorem at_origin (h : ℝ) (m i : ℕ) : s.path h m i 0 = s.poly i 0 :=
  origin _

omit [Fintype I] in
theorem continuous_load (h : ℝ) (i : ℕ) : Continuous (s.applied h i) := by
  unfold applied affine
  exact continuous_const.add ((continuous_id'.div_const _).smul continuous_const)

theorem reconstruct (hh : 0 < h) (hm : 1 ≤ m) (hc : s.Fits g h m N p) :
    Reconstruction g N h (s.applied h) (s.path h m) (s.error g h m) := by
  refine ⟨fun i hi => trial g hh hm (hc.degrees i hi) _ _,fun i hi => ?_⟩
  rw [at_origin,hc.link i hi]
  exact (endpoint hh _).symm

theorem covers (hh : 0 < h) (hc : s.Fits g h m N p) :
    Covers g N h (s.error g h m) s.pay :=
  fun i hi => le_trans (cost_covers g hh m _ _) (hc.envelope i hi)

theorem no_drift (hc : s.Fits g h m N p) (i : ℕ) (hi : i < N) (t : ℝ) :
    (s.error g h m i t).1 = 0 := by
  simp only [error, perturbation, curve, Prod.smul_fst, Prod.fst_sum]
  rw [Finset.sum_eq_zero fun j hj => by
    rw [hc.kinematic i hi j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),smul_zero], smul_zero]

theorem measured (g : Mesh I R) (hh : 0 < h) (m n : ℕ) (k : Fin 4) :
    s.thermal g h m n k = amount g n h k (s.path h m) := by
  exact Finset.sum_congr rfl fun i _ => (dose_eq g hh m (s.poly i) k).symm

end Program

end Kasumi.Grid

namespace Kasumi.Grid
open Mesh

abbrev Channels := Fin 4 → ℝ

def bar (A b : ℝ) := Real.sqrt (2*A)*b + b^2/2

theorem bar_mono {A a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : bar A a ≤ bar A b :=
  add_le_add (mul_le_mul_of_nonneg_left hab (Real.sqrt_nonneg _))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab 2) zero_le_two)

/-- One budget pays for the joint discrepancy of all four square-root
doses. This preserves the aggregate bound even when many channels are active. -/
structure LossBound (actual reported : Channels) (b : ℝ) : Prop where
  exact_nonneg : ∀ k, 0 ≤ actual k
  nonneg : ∀ k, 0 ≤ reported k
  radius : 0 ≤ b
  joint : 2 * (∑ k, (Real.sqrt (reported k) - Real.sqrt (actual k))^2) ≤ b^2

namespace LossBound
variable {v w : Channels} {b : ℝ} (hc : LossBound v w b)
include hc

theorem scale {B : ℝ} (h : b ≤ B) : LossBound v w B :=
  ⟨hc.exact_nonneg, hc.nonneg, hc.radius.trans h,
    hc.joint.trans (pow_le_pow_left₀ hc.radius h 2)⟩

theorem root_le {a : ℝ}
    (ha : a^2 ≤ ∑ k, (Real.sqrt (w k) - Real.sqrt (v k))^2) :
    |a| ≤ b / Real.sqrt 2 := by
  refine le_of_sq_le_sq ?_ (div_nonneg hc.radius (Real.sqrt_nonneg _))
  rw [div_pow, sq_abs,Real.sq_sqrt zero_le_two]
  linarith only [ha,hc.joint]

theorem each (k : Fin 4) : |v k - w k| ≤ bar (w k) b :=
  Midpoint.heat_bar (hc.nonneg k) (hc.exact_nonneg k) (hc.root_le
    (Finset.single_le_sum (f := fun i => (Real.sqrt (w i)-Real.sqrt (v i))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)))

theorem total : |(∑ k, v k) - ∑ k, w k| ≤ bar (∑ k, w k) b := by
  have m := Midpoint.root_gaps Finset.univ
    (fun k => Real.sqrt (w k)) (fun k => Real.sqrt (v k))
  simp only [Real.sq_sqrt (hc.nonneg _),Real.sq_sqrt (hc.exact_nonneg _)] at m
  exact Midpoint.heat_bar (Finset.sum_nonneg fun k _ => hc.nonneg k)
    (Finset.sum_nonneg fun k _ => hc.exact_nonneg k) (hc.root_le m)

end LossBound

end Kasumi.Grid

namespace Kasumi.Grid
open Mesh Mesh.Polynomial Mesh.History Set
variable {I R : Type} [Fintype I] [Fintype R] {g : Mesh I R}
  {h : ℝ} {m N n : ℕ} {p : State I}
namespace Program
variable (s : Program I)

structure Certified (g : Mesh I R) (h : ℝ) (m N : ℕ) (p : State I) (X : Path I) : Prop where
  solution : History.Certificate g N h (s.applied h) p (s.path h m) (s.error g h m) X 0 s.pay
  costs : ∀ n ≤ N, 0 ≤ s.radius n
  gram : ∀ n ≤ N, LossBound (fun k => amount g n h k X) (s.thermal g h m n) (s.radius n)
  nodes : ∀ n ≤ N, g.energyNorm (s.poly n 0 - X n 0) ≤ s.radius n
  motion : ∀ n ≤ N, position g (s.poly n 0 - X n 0) ≤ (n:ℝ) * h * s.radius n
  continuous_motion : ∀ n < N, ∀ t ∈ Icc 0 h, ∀ i,
    |(s.path h m n t).1 i - (X n t).1 i| ≤
    ((n:ℝ)+1)*h*s.radius (n+1) / Real.sqrt (g.mass i)

theorem verify (hh : 0 < h) (hm : 1 ≤ m) (hc : s.Fits g h m N p) :
    ∃ X, s.Certified g h m N p X := by
  have hr := s.reconstruct hh hm hc
  have hd := s.covers hh hc
  have h0 : s.path h m 0 0 = p := by rw [at_origin,hc.initial]
  obtain ⟨X, H⟩ := History.certify g hh.le
    (fun i _ => (s.continuous_load h i).continuousOn) p hr (D:=0)
      (by simp [h0,energyNorm,square,row]) hd
  have same : s.path h m 0 0 = X 0 0 := h0.trans H.initial.symm
  have hi : g.energyNorm (s.path h m 0 0 - X 0 0) ≤ 0 := by
    simp [same,energyNorm,square,row]
  have pos : position g (s.path h m 0 0 - p) = 0 := by
    simp [h0,position,energyNorm,square,row]
  have travel (n : ℕ) (hn : n ≤ N) :=
    travel_bound hh.le hd (fun i u t _ => s.no_drift hc i u t) (D:=0) hn
  have costs (n : ℕ) (hn : n ≤ N) := budget_nonneg hh.le hd hn (le_refl (0:ℝ))
  refine ⟨X,H,costs,?_,?_,?_,?_⟩
  · intro n hn
    rw [show s.thermal g h m n = fun k => amount g n h k (s.path h m) from
      funext (s.measured g hh m n)]
    exact ⟨fun k => amount_nonneg g n hh.le k X, fun k => amount_nonneg g n hh.le k (s.path h m),
      costs n hn,(le_add_of_nonneg_left (g.square_nonneg _)).trans (H.joint n hn)⟩
  · intro n hn
    rw [← s.at_origin h m n]
    exact node_error hh.le H.path hr hi hd hn
  · intro n hn
    rw [← s.at_origin h m n]
    have e := node_motion hh.le H.path hr hi hd hn
    rw [H.initial,pos,zero_add] at e
    exact e.trans (travel n hn)
  · intro n hn t ht i
    apply (H.displacement n hn t ht i).trans
    rw [pos,zero_add,← Nat.cast_one (R:=ℝ),← Nat.cast_add]
    exact div_le_div_of_nonneg_right (travel (n+1) hn) (Real.sqrt_nonneg _)

end Program

end Kasumi.Grid

namespace Kasumi.Grid
open Mesh Mesh.Polynomial Mesh.History Set
variable {I R : Type} [Fintype I] [Fintype R] {g : Mesh I R}
  {h : ℝ} {m N n : ℕ} {p : State I}
namespace Program.Certified
variable {s : Program I} {X : Path I}

theorem reported_velocity (hs : s.Certified g h m N p X) (hn : n ≤ N)
    (v : Field I) (i : I) :
    |v i - (X n 0).2 i| ≤ |v i - (s.poly n 0).2 i| + s.radius n / Real.sqrt (g.mass i) := by
  apply (abs_sub_le _ ((s.poly n 0).2 i) _).trans
  exact add_le_add_left ((velocity_control g (s.poly n 0 - X n 0) i).trans
    (div_le_div_of_nonneg_right (hs.nodes n hn) (Real.sqrt_nonneg _))) _

theorem reported_displacement (hs : s.Certified g h m N p X) (hn : n ≤ N)
    (d : Field I) (i : I) :
    |d i - (X n 0).1 i| ≤ |d i - (s.poly n 0).1 i| +
      (n:ℝ)*h*s.radius n / Real.sqrt (g.mass i) := by
  apply (abs_sub_le _ ((s.poly n 0).1 i) _).trans
  exact add_le_add_left ((position_component g (s.poly n 0 - X n 0) i).trans
    (div_le_div_of_nonneg_right (hs.motion n hn) (Real.sqrt_nonneg _))) _

end Program.Certified

open Mesh.Midpoint in
theorem midpoint_losses (hh : 0 ≤ h) {F : ℕ → Field I} {x : ℕ → State I}
    (q : Midpoint.Certificate g h F x N) (hn : n ≤ N) :
    LossBound (H g h (solve g h F (x 0)) n) (H g h x n) (Midpoint.budget g h F x n) :=
  ⟨H_nonneg g hh _ _, H_nonneg g hh _ _, Midpoint.budget_nonneg g h F x n,
    (le_add_of_nonneg_left (g.square_nonneg _)).trans (q.joint n hn)⟩

end Kasumi.Grid

end

#print axioms Kasumi.Grid.Program.at_origin
#print axioms Kasumi.Grid.Program.continuous_load
#print axioms Kasumi.Grid.Program.reconstruct
#print axioms Kasumi.Grid.Program.covers
#print axioms Kasumi.Grid.Program.no_drift
#print axioms Kasumi.Grid.Program.measured
#print axioms Kasumi.Grid.bar_mono
#print axioms Kasumi.Grid.LossBound.scale
#print axioms Kasumi.Grid.LossBound.root_le
#print axioms Kasumi.Grid.LossBound.each
#print axioms Kasumi.Grid.LossBound.total
#print axioms Kasumi.Grid.Program.verify
#print axioms Kasumi.Grid.Program.Certified.reported_velocity
#print axioms Kasumi.Grid.Program.Certified.reported_displacement
#print axioms Kasumi.Grid.midpoint_losses
