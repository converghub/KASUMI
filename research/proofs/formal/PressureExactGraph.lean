import PressureExactPencil
import PressureWorkRational

/-! Incidence, conductance, storage and load expressions transport coordinatewise, allowing arbitrary finite multigraphs. -/
noncomputable section
namespace Kasumi.PressureExact
open Finset PressureWork Classical

def FixedVec {I : Type*} (x : ℝ) (y : ℂ) (v : Vec I) :=
  ∀ i, Tracks x y (v i) (v i)

variable {I V E : Type*} {x : ℝ} {y : ℂ}

theorem fixed_rat {v : Vec I} (hv : RationalVec v) : FixedVec x y v := by
  obtain ⟨a,ha⟩ := hv
  intro i
  rw [ha,Complex.ofReal_ratCast]
  exact tracks_rat _

theorem fixed_sub {v w : Vec I} (hv : FixedVec x y v) (hw : FixedVec x y w) :
    FixedVec x y (v-w) := by
  intro i
  rw [Pi.sub_apply,Complex.ofReal_sub]
  exact tracks_sub (hv i) (hw i)

theorem fixed_twins {v : Vec I} (hv : FixedVec x y v) : Twins x y v v 0 :=
  fun i => hv i

theorem tracks_diag {d : Vec I} (hd : FixedVec x y d) :
    TracksMap x y (diagonal d) :=
  fun _ _ _ h i => packed_scale (hd i) (h i)

theorem diag_symm [Fintype I] (d : Vec I) : symmetricMap (diagonal d) := by
  intro u v
  rw [diag_dot,diag_dot,commute]

theorem fixed_square [Fintype I] {w z : Vec I} (hw : FixedVec x y w)
    (hz : FixedVec x y z) : Tracks x y (sqN w z) (sqN w z) := by
  have h := twins_dot (fixed_twins hz) (tracks_diag hw (fixed_twins hz))
  simpa only [diag_dot, map_zero, LinearMap.zero_apply, sub_zero, zero_add] using h

variable (g : Mesh V E)

theorem fixed_resistance (h : Related x y) (hw : FixedVec x y g.w) :
    FixedVec x y (R g) := by
  intro i
  rw [R,Complex.ofReal_inv]
  exact tracks_inv h (hw i)

theorem tracks_degree (e : E) (i : V) :
    Tracks x y (degreeWeight g e i) (degreeWeight g e i) := by
  unfold degreeWeight
  rw [Complex.ofReal_sub]
  apply tracks_sub
  · split <;> first | exact tracks_zero | exact tracks_one
  · split <;> first | exact tracks_zero | exact tracks_one

theorem tracks_jump (hw : FixedVec x y g.w) {z u v : Vec V} (h : Twins x y z u v) :
    Twins x y (J g z) (J g u) (J g v) :=
  fun e => packed_scale (hw e) (tracks_sub (h (g.dst e)) (h (g.src e)))

variable [Fintype E]

theorem tracks_net {z u v : Vec E} (h : Twins x y z u v) :
    Twins x y (B g z) (B g u) (B g v) := by
  intro i
  simp only [net]
  exact packed_sum _ (fun e => packed_scale (tracks_degree g e i) (h e))

theorem tracks_mesh (hw : FixedVec x y g.w) (hs : FixedVec x y g.s) :
    TracksMap x y (A g) := by
  intro z u v ht
  simp only [applyA]
  exact twins_add (tracks_net g (tracks_jump g hw ht)) (tracks_diag hs ht)

theorem positive_mesh [Fintype V] : PositiveForm (A g) :=
  ⟨self_adjoint g,energy_nn g,fun z he => (PressureWork.null g z).mpr ((kernel g z).mp he)⟩

end Kasumi.PressureExact
#print axioms Kasumi.PressureExact.fixed_rat
#print axioms Kasumi.PressureExact.fixed_sub
#print axioms Kasumi.PressureExact.fixed_twins
#print axioms Kasumi.PressureExact.tracks_diag
#print axioms Kasumi.PressureExact.diag_symm
#print axioms Kasumi.PressureExact.fixed_square
#print axioms Kasumi.PressureExact.fixed_resistance
#print axioms Kasumi.PressureExact.tracks_degree
#print axioms Kasumi.PressureExact.tracks_jump
#print axioms Kasumi.PressureExact.tracks_net
#print axioms Kasumi.PressureExact.tracks_mesh
#print axioms Kasumi.PressureExact.positive_mesh
