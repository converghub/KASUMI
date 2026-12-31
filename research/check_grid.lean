import grid_solution

/-!
A one-face, one-step regression for Archive.solve. This small archive
uses four bits for the upward square-root rounding. Its four dampers have
weights 1, 2, 4 and 5. A spring acts in the first row.

All rays start at x = 1/2 in a cell of unit width. The four target speeds
are 1, 1, 1 and 3. The centre speed is 2. The two rules give identical
pressure knots at t = 0 and t = 1/2, yet the swept heat differs. The
constant reconstructed velocity is 1. Stopping with that same midpoint
velocity leaves a nonzero momentum residual.

The test works directly on the integer model. The CAE reader, triangulation
and full 3D simulation are outside this tiny instance.
-/

open Kasumi.Grid Kasumi.Grid.Incident Kasumi.Grid.Integer.Sparse

namespace GridCheck

def u : Units := ⟨1,2,2,1,100, by decide, by decide, by decide, by decide, by decide⟩
def m : Model :=
  ⟨2,3,4,1,#[32],#[⟨[(0,1)],8,1,0⟩,⟨[(0,1)],0,2,1⟩,
      ⟨[(0,1)],0,4,2⟩,⟨[(0,1)],0,5,3⟩]⟩

def ray (s : ℤ) (h : 0 < s) : Column u := ⟨0,1,s,4,h,by decide⟩

def rays : Fin 4 → Column u :=
  ![ray 2 (by decide),ray 2 (by decide),ray 2 (by decide),ray 6 (by decide)]

def step : ℕ → Series
  | 0 => ⟨#[#[0],#[4]],#[#[4],#[0]],#[4],#[8]⟩
  | _ => ⟨#[#[4]],#[#[4]],#[],#[]⟩

def track (r : Fin 4 → Column u) : Track m u 1 :=
  ⟨⟨fun _ => ⟨0,by decide⟩,fun _ => r⟩,step⟩

def motion : ℕ → Motion
  | 0 => ⟨#[0],#[4],#[4]⟩
  | _ => ⟨#[4],#[4],#[]⟩

def a : Archive m u 1 :=
  ⟨⟨1,1,4⟩,track rays,some (track (fun _ => ray 4 (by decide))),motion⟩

def r := a.receipt 1

theorem mesh_ok : m.check = true := by decide +kernel
theorem archive_ok : a.check 1 = true := by decide +kernel

/- The last three entries measure the change of illumination rule, time
discretization and iteration stopping, in that order. -/
def centers : Fin 8 → ℚ :=
  ![83/400,1/24,1/12,1/6,5/24,-33/400,1/8,-1/12]

def radii : Fin 8 → ℚ :=
  ![1/200,21/2048,29/2048,41/2048,45/2048,1881/25600,5181/51200,33/512]

theorem numbers : ∀ i, r.values i = centers i ∧ r.bars 4 i = radii i := by
  decide +kernel

theorem totals : r.total = 283/400 ∧ r.totalBar 4 = 1881/51200 ∧
    r.stopped = 2/3 ∧ r.netError 4 = 2383/30720 := by
  decide +kernel

/-- The three numerical differences have signs −, +, −. The five physical
contributions stay strictly positive over their entire certified intervals. -/
def resolved (x : Ledger) : Prop :=
  ∀ i : Fin 8, if i.val < 5 ∨ i = 6 then 0 < x.values i else x.values i < 0

theorem signs (x : Ledger)
    (h : ∀ i : Fin 8, |x.values i - (centers i:ℝ)| ≤ (radii i:ℝ)) : resolved x := by
  have margins : ∀ i : Fin 8, if i.val < 5 ∨ i = 6 then
      radii i < centers i else centers i < -radii i := by decide +kernel
  intro i
  have hi := abs_le.mp (h i)
  have gap := margins i
  split
  · rename_i pos
    rw [if_pos pos] at gap
    have g : (radii i:ℝ) < (centers i:ℝ) := by exact_mod_cast gap
    linarith only [g, hi.1]
  · rename_i neg
    rw [if_neg neg] at gap
    have g : (centers i:ℝ) < -(radii i:ℝ) := by exact_mod_cast gap
    linarith only [g, hi.2]

def f := a.frame (a.timeline 1) 1

theorem motion_and_work :
    f.limits.velocity = 1/128 ∧ f.limits.displacement = 1/256 ∧
    f.limits.correctedV = 1/128 ∧ f.limits.correctedD = 1/256 ∧
    f.limits.midpointV = 1/64 ∧ f.limits.midpointD = 1/128 ∧
    f.energy = 25/3 ∧ f.work = 3/4 ∧ a.energy 0 = 8 ∧
    f.reading.stopped = f.reading.sampled + f.work + a.energy 0 - f.energy := by
  decide +kernel

/-- All enclosures and the closed sum refer to the same pair of histories. -/
theorem end_to_end :
    ∃ X Y, (a.run mesh_ok).Certificate (m.dense mesh_ok).mesh 1 X Y ∧
      a.Joint mesh_ok 1 X Y f ∧
      let x := (a.run mesh_ok).exactLedger (m.dense mesh_ok).mesh X Y 1
      (∀ i, |x.values i - (centers i:ℝ)| ≤ (radii i:ℝ)) ∧
      resolved x ∧ |x.target.total - 283/400| ≤ 1881/51200 ∧
      |x.target.total - 2/3| ≤ 2383/30720 ∧ ∑ i, x.values i = 2/3 := by
  obtain ⟨X,Y,hs,hr,_⟩ := a.solve mesh_ok archive_ok
  let x := (a.run mesh_ok).exactLedger (m.dense mesh_ok).mesh X Y 1
  have joint := hr 1 le_rfl
  have h : r.Certificate x 4 := by
    have q := joint.heat
    rw [a.frame_eq] at q
    exact q
  have bounds (i : Fin 8) : |x.values i - (centers i:ℝ)| ≤ (radii i:ℝ) := by
    rw [← (numbers i).1, ← (numbers i).2]
    exact h.eight i
  refine ⟨X,Y,hs,joint,bounds,signs x bounds,?_⟩
  have exactSum := h.closed
  have width := h.total
  have net := h.error
  obtain ⟨ht,hb,hsum,hn⟩ := totals
  rw [hsum] at exactSum
  rw [ht,hb] at width
  rw [hsum,hn] at net
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at exactSum width net
  exact ⟨width,net,exactSum⟩

/- Fail closed on a bad mesh, a false pressure knot, an unlinked polynomial
and a mismatch between the saved midpoint and the following endpoint. -/
example : ({m with m2 := #[0]}).check = false := by decide +kernel

example : ({m with rows := #[⟨[(1,1)],8,1,0⟩]}).check = false := by decide +kernel

example : ({a with target := {a.target with
    step := fun i => if i = 0 then {step i with G := #[7]} else step i}}).check 1 =
    false := by decide +kernel

example : ({a with alternative := some {a.selected with
    step := fun i => if i = 1 then {step i with D := #[#[5]]} else step i}}).check 1 =
    false := by decide +kernel

example : ({a with motion := fun i =>
    if i = 0 then {motion i with W := #[3]} else motion i}).check 1 = false := by
  decide +kernel

/- A changed iterate together with the corresponding endpoint is legitimate.
It must change the signed work. -/
def other : Archive m u 1 :=
  {a with motion := fun i =>
    if i = 0 then ⟨#[0],#[4],#[3]⟩ else ⟨#[3],#[2],#[]⟩}

example : other.check 1 = true ∧ (other.receipt 1).values 7 = 195/32 ∧
    (other.receipt 1).values 7 ≠ centers 7 := by
  decide +kernel

/- Separate a local rigid rotation from a shear with the same curl.
The unperturbed characteristic cubic has a negative discriminant only
in the first case. Enough uncertainty must prevent a positive verdict. -/
namespace Rotor
open Rotation

def scalar (x : ℚ) : Reading := ⟨x,0⟩

def spin (r : ℚ) : Tensor Reading :=
  !![scalar 0, ⟨-1,r⟩, scalar 0; ⟨1,r⟩, scalar 0, scalar 0; scalar 0, scalar 0, scalar 0]

def shear : Tensor Reading :=
  !![scalar 0, scalar (-2), scalar 0; scalar 0, scalar 0, scalar 0; scalar 0, scalar 0, scalar 0]

example : (evaluate shear).value = 0 ∧ (evaluate (spin 0)).value = -4 := by
  decide +kernel

example : 0 ≤ (evaluate (spin 1)).value + (evaluate (spin 1)).radius := by
  decide +kernel

theorem rotation {A : Tensor ℝ} (h : ∀ i j, (spin (1/100) i j).Valid (A i j)) :
    Swirling A := by
  apply detected h
  decide +kernel

end Rotor

end GridCheck
