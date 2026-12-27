import FanCarrier

noncomputable section
namespace Kasumi.Fan
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
open Buried (Range Admits guard speed upstream compressed rate window lag core width meet outer load
  strong guard_pos window_pos window_lt rho_pre rho_post thin thin_pos density_thin reciprocal)
attribute [local simp] SlipShock.final_coord

open Buried (Train testSum)
open BuriedWeak (times Index site finish boundary ok)
open BuriedFV (lower_admits upper_admits)
variable {a : Range} {p q x t : ℝ} (hp : Admits a p) (hq : Admits a q) (hle : p ≤ q)
  (ht : t ∈ times a)

variable (D B z α c r : ℝ) (hr : r^2=1) (i : I)

variable (T : Train a) (ξ : ℝ)
def probePoint (a : Range) (D ξ t : ℝ) (k : ℕ) (r : ℝ) :=
  site ξ k + D*t + r*station a t

def laboratoryZ (t X : ℝ) := (stateAt D B α T ξ t X z i).v 2

theorem lab_at (D ξ t X : ℝ) {n : ℕ} (U : Fin n → AtlasAt) (k : Fin n)
    (hX : X ∈ Ioc (boundary ξ D t k.val) (boundary ξ D t (k.val+1))) :
    labBuild D ξ n U t X = U k t X := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    cases k using Fin.lastCases with
    | last =>
      have hh : ¬X ≤ boundary ξ D t n := not_le.mpr hX.1
      rw [labBuild,if_neg hh]
    | cast k =>
      have hh : X ≤ boundary ξ D t n := hX.2.trans
        (BuriedWeak.boundary_order ξ n (k.val+1) (Nat.succ_le_of_lt k.isLt) D t)
      rw [labBuild,if_pos hh]
      exact ih _ k hX

theorem sample_tile (k : Index T) {t X : ℝ}
    (hX : X ∈ Ioc (site ξ k.val+D*t-2) (site ξ k.val+D*t+2)) :
    sampleAt D α T ξ t X=tileSample (ok T k) D α (site ξ k.val) t X := by
  rw [BuriedWeak.edge_left,BuriedWeak.edge_right] at hX
  exact lab_at D ξ t X (fun k : Index T => tileSample (ok T k) D α (site ξ k.val)) k hX

include ht hr
theorem station_location (k : Index T) :
    probePoint a D ξ t k.val r ∈ Ioc (site ξ k.val+D*t-2) (site ξ k.val+D*t+2) := by
  obtain ⟨hl,hu⟩ := station_inside ht
  unfold probePoint
  rcases sq_eq_one_iff.mp hr with he|he <;> rw [he] <;> constructor <;> linarith

theorem station_value (k : Index T) :
    laboratoryZ D B z α i T ξ t (probePoint a D ξ t k.val r) =
      markerZ z α r t (upstream (T.points.get k)*lever a a.lo) := by
  rw [laboratoryZ,stateAt,sample_tile D α T ξ k (station_location ht D r hr T ξ k)]
  exact (tile_velocity (ok T k) ht D B z α (site ξ k.val) r hr i
    (station_inside ht).1).trans (congrArg (markerZ z α r t) (calibration (ok T k) ht))

end Kasumi.Fan
#print axioms Kasumi.Fan.lab_at
#print axioms Kasumi.Fan.sample_tile
#print axioms Kasumi.Fan.station_location
#print axioms Kasumi.Fan.station_value
