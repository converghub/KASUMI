import grid_report

/-! The same solution encloses all eight heating and error coordinates, every face and the independently accumulated mechanical balance at every recorded time. -/
noncomputable section

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

def peak {α : Type} [LinearOrder α] [Zero α] {n : ℕ} (f : Fin n → α) : α :=
  (Array.ofFn f).foldl max 0

theorem le_peak {α : Type} [LinearOrder α] [Zero α] {n : ℕ}
    (f : Fin n → α) (i : Fin n) : f i ≤ peak f := by
  have h (l : List α) (a : α) : a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
    induction l generalizing a with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨h0,h1⟩ := ih (max a x)
      constructor
      · exact (le_max_left a x).trans h0
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact (le_max_right _ _).trans h0
        · exact h1 _ hy
  rw [peak,← Array.foldl_toList]
  exact (h _ _).2 _ (Array.mem_toList.mpr (Array.mem_ofFn.mpr ⟨i,rfl⟩))

def deviation (n : ℕ) (d a : ℤ) (x y : Array ℤ) : ℚ :=
  ((peak (fun i : Fin n => |a * get x i - get y i|) : ℤ) : ℚ) / ((d * a : ℤ):ℚ)

theorem deviation_bound {d a : ℤ} (hd : 0 < d) (ha : 0 < a) (x y : Array ℤ)
    (i : Fin n) :
    |scaled d (vector n x) i - scaled (d*a) (vector n y) i| ≤
      (deviation n d a x y:ℝ) := by
  have p : 0 < (a:ℝ) := by exact_mod_cast ha
  have q : 0 < (d:ℝ) := by exact_mod_cast hd
  simp only [scaled,vector,deviation,Rat.cast_div,Rat.cast_mul,Rat.cast_intCast,Int.cast_mul]
  rw [← mul_div_mul_left (get x i:ℝ) (d:ℝ) p.ne',mul_comm (a:ℝ) (d:ℝ),
    ← sub_div,abs_div,abs_of_pos (mul_pos q p)]
  apply div_le_div_of_nonneg_right _ (mul_pos q p).le
  simpa only [Int.cast_abs,Int.cast_sub,Int.cast_mul] using
    (Int.cast_le (R:=ℝ)).mpr (le_peak (fun j : Fin n => |a * get x j - get y j|) i)

namespace Model

def amplification (m : Model) (bits : ℕ) : ℚ :=
  upper bits (peak (fun i : m.Col => 2*(m.L:ℚ)/(get m.m2 i:ℚ)))

theorem component (hc : m.check = true) (bits : ℕ) (i : m.Col) {b : ℝ} (hb : 0 ≤ b) :
    b / Real.sqrt ((m.dense hc).mesh.mass i) ≤ b * (m.amplification bits:ℝ) := by
  rw [div_eq_mul_inv, ← Real.sqrt_inv]
  apply mul_le_mul_of_nonneg_left _ hb
  apply le_trans _ (upper_bound bits _)
  apply Real.sqrt_le_sqrt
  simp only [dense,Integer.Model.mesh,vector,inv_div]
  simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_intCast] using
    (Rat.cast_le (K:=ℝ)).mpr (le_peak (fun j : m.Col => 2*(m.L:ℚ)/(get m.m2 j:ℚ)) i)

end Model

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

structure Envelope where
  velocity : ℚ
  displacement : ℚ
  correctedV : ℚ
  correctedD : ℚ
  midpointV : ℚ
  midpointD : ℚ

namespace Archive
variable (a : Archive m u K)

def dv (n : ℕ) := deviation m.m2.size m.S a.settings.amp (a.motion n).V
  (term (a.target.step n).V 0)

def dd (n : ℕ) := deviation m.m2.size (m.T*m.S) a.settings.amp (a.motion n).D
  (term (a.target.step n).D 0)

/-- The same mass factor controls the entire staggered field, including
both sides of a fluid and solid interface. -/
def envelope (n : ℕ) (r : Readout) : Envelope :=
  let w := m.amplification a.settings.bits
  let t := (n:ℚ) / m.T
  let b := r.targetCost * w
  let c := r.cap * w
  ⟨a.dv n+b,a.dd n+t*b,b,t*b,c,t*c⟩

variable (hc : m.check = true)

def Covers (n : ℕ) (X : Path m.Col) (e : Envelope) : Prop :=
  let x := (a.run hc).states n
  let y := (a.run hc).target.run.poly n 0
  let z := (a.run hc).limit (m.dense hc).mesh n
  ∀ i : m.Col,
    |x.2 i - (X n 0).2 i| ≤ (e.velocity:ℝ) ∧
    |x.1 i - (X n 0).1 i| ≤ (e.displacement:ℝ) ∧
    |y.2 i - (X n 0).2 i| ≤ (e.correctedV:ℝ) ∧
    |y.1 i - (X n 0).1 i| ≤ (e.correctedD:ℝ) ∧
    |x.2 i - z.2 i| ≤ (e.midpointV:ℝ) ∧
    |x.1 i - z.1 i| ≤ (e.midpointD:ℝ)

theorem velocity_gap (hp : a.Passed N) (n : ℕ) (i : m.Col) :
    |((a.run hc).states n).2 i - ((a.run hc).target.run.poly n 0).2 i| ≤ (a.dv n:ℝ) :=
  deviation_bound (m.valid hc).unit hp.amp _ _ i

theorem displacement_gap (hp : a.Passed N) (n : ℕ) (i : m.Col) :
    |((a.run hc).states n).1 i - ((a.run hc).target.run.poly n 0).1 i| ≤ (a.dd n:ℝ) := by
  have h := deviation_bound (mul_pos (m.valid hc).time (m.valid hc).unit) hp.amp
    (a.motion n).D (term (a.target.step n).D 0) i
  change |scaled (m.S*m.T) _ i - _| ≤ _
  rw [mul_comm m.S m.T]
  exact h

end Archive

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}
namespace Archive
variable (a : Archive m u K) (hc : m.check = true)

theorem elapsed (n : ℕ) : (((n:ℚ)/m.T:ℚ):ℝ) = (n:ℝ)*(a.run hc).step := by
  simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast, run,Integer.Model.h,
    Model.dense,div_eq_mul_inv,one_mul,Rat.cast_inv,Rat.cast_mul]

theorem covers (hp : a.Passed N) {X Y : Path m.Col}
    (hz : (a.run hc).Certificate (m.dense hc).mesh N X Y) (hn : n ≤ N) :
    a.Covers hc n X (a.envelope n (a.receipt n)) := by
  intro i
  have h := hz.physical
  have e := Model.component hc a.settings.bits i (h.costs n hn)
  have qp := (a.run hc).step_pos hz.data
  have ts := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) qp.le
  have t := mul_le_mul_of_nonneg_left e ts
  rw [← mul_div_assoc] at t
  have b := hz.data.upper n hn
  have d := div_le_div_of_nonneg_right b
    (Real.sqrt_nonneg ((m.dense hc).mesh.mass i))
  have c := d.trans (Model.component hc a.settings.bits i
    ((Midpoint.budget_nonneg _ _ _ _ n).trans b))
  simp only [envelope,Rat.cast_add,Rat.cast_mul,a.elapsed hc,a.upper_cost hc,a.cap_eq]
  refine ⟨(h.reported_velocity hn _ i).trans (add_le_add (a.velocity_gap hc hp n i) e),
    (h.reported_displacement hn _ i).trans (add_le_add (a.displacement_gap hc hp n i) t),
    ?_,?_,(hz.midpoint.velocity n hn i).trans c,
    (hz.midpoint.displacement n hn i).trans (mul_le_mul_of_nonneg_left c ts)⟩
  · have v := h.reported_velocity hn (((a.run hc).target.run.poly n 0).2) i
    rw [sub_self,abs_zero,zero_add] at v
    exact v.trans e
  · have v := h.reported_displacement hn (((a.run hc).target.run.poly n 0).1) i
    rw [sub_self,abs_zero,zero_add] at v
    exact v.trans t

theorem certifyFields (hp : a.check N = true) :
    ∃ X Y, (a.run hc).Certificate (m.dense hc).mesh N X Y ∧
      ∀ n ≤ N, (a.receipt n).Certificate
        ((a.run hc).exactLedger (m.dense hc).mesh X Y n) a.settings.bits ∧
        a.Covers hc n X (a.envelope n (a.receipt n)) := by
  obtain ⟨X,Y,hz,hq⟩ := a.certify hc hp
  exact ⟨X,Y,hz,fun n hn => ⟨hq n hn, a.covers hc (a.passed hp) hz hn⟩⟩

end Archive

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}
namespace Archive
variable (a : Archive m u K)

def energy (n : ℕ) : ℚ :=
  let d := m.applyB (a.motion n).D
  let v := (a.motion n).V
  let t := total fun i : m.Col => m.T^2*m.C*get m.m2 i*(get v i)^2
  let w := total fun j : m.Line => 2*m.rows[j].k*(get d j)^2
  ((t+w:ℤ):ℚ) / denominator m / 2

def workPiece (n : ℕ) : ℤ :=
  let x := a.input n
  total fun i : m.Col => m.T*m.C*(get x.F i + get x.G i)*get x.W i

def external (n : ℕ) : ℚ :=
  ((total fun i : Fin n => a.workPiece i:ℤ):ℚ) / denominator m

variable (hc : m.check = true)

theorem energy_eq (n : ℕ) : (a.energy n:ℝ) =
    (m.dense hc).mesh.square ((a.run hc).states n)/2 := by
  let e := m.dense hc
  change _ = e.mesh.square (e.state (vector _ (a.motion n).D) (vector _ (a.motion n).V))/2
  rw [Integer.Model.stored_unit,Integer.Model.stored]
  simp only [energy,total_eq,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat]
  rw [← m.applyB_eq hc]
  rfl

theorem external_eq (h : a.Passed N) (hn : n ≤ N) :
    (a.external n:ℝ) = Midpoint.work (a.run hc).step (a.run hc).chosen.run.mean
      (a.run hc).states n := by
  rw [a.mean hc]
  change _ = Midpoint.work (m.dense hc).h (m.forcing hc a.input) (m.nodes hc a.input) n
  rw [m.supplied_eq hc a.input h.chain n hn]
  simp only [external,total_eq,Rat.cast_div,Rat.cast_intCast]
  rw [Fin.sum_univ_eq_sum_range a.workPiece]
  simp only [Model.supplied,workPiece,total_eq]
  rfl

include hc in
theorem balance (h : a.Passed N) (hn : n ≤ N) :
    (a.receipt n).stopped = (a.receipt n).sampled + a.external n + a.energy 0 - a.energy n := by
  apply Rat.cast_injective (α:=ℝ)
  rw [a.stopped hc h hn,Rat.cast_sub,Rat.cast_add,Rat.cast_add,a.energy_eq hc,
    a.energy_eq hc,a.external_eq hc h hn]
  have hs : ((a.receipt n).sampled:ℝ) = (a.run hc).chosen.beam.sampled n := by
    rw [receipt_eq]
    exact m.beamSample_eq _ _
  rw [hs,Run.stopped]
  ring

end Archive

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}

/-- Stage evaluations are independent once the histories have been
read back. Both caches are shared by all the reported times. -/
structure Timeline where
  stages : Array (Task Summary)
  forces : Array (Task ℤ)

structure Frame where
  reading : Readout
  limits : Envelope
  energy : ℚ
  work : ℚ

namespace Archive
variable (a : Archive m u K)

def timeline (N : ℕ) : Timeline :=
  ⟨jobs N a.stage, jobs N a.workPiece⟩

def frame (t : Timeline) (n : ℕ) : Frame :=
  let r := a.summarize n (lookup t.stages a.stage)
  let force := lookup t.forces a.workPiece
  let w := ((total fun i : Fin n => force i:ℤ):ℚ) / denominator m
  ⟨r,a.envelope n r,a.energy n,w⟩

theorem frame_eq (N n : ℕ) :
    a.frame (a.timeline N) n =
      ⟨a.receipt n,a.envelope n (a.receipt n),a.energy n,a.external n⟩ := by
  simp only [frame,timeline,lookup_eq,receipt_eq,external]

variable (hc : m.check = true)

structure Joint (n : ℕ) (X Y : Path m.Col) (f : Frame) : Prop where
  heat : f.reading.Certificate
    ((a.run hc).exactLedger (m.dense hc).mesh X Y n) a.settings.bits
  transfer : Ledger.Valid ((a.run hc).exactLedger (m.dense hc).mesh X Y n)
    f.reading.ledger f.reading.targetSlack f.reading.targetCost f.reading.widths f.reading.same
  fields : a.Covers hc n X f.limits
  energy : (f.energy:ℝ) = (m.dense hc).mesh.square ((a.run hc).states n)/2
  work : (f.work:ℝ) = Midpoint.work (a.run hc).step (a.run hc).chosen.run.mean
    (a.run hc).states n
  balance : f.reading.stopped = f.reading.sampled + f.work + a.energy 0 - f.energy

/-- Entry point for the grid experiment. The loops over faces, loads and
integer polynomial coefficients are executable. No stability constant,
exact field, heat observation or computed error bar is a premise. -/
theorem integrated (hp : a.check N = true) :
    ∃ X Y, (a.run hc).Certificate (m.dense hc).mesh N X Y ∧
      ∀ n ≤ N, a.Joint hc n X Y (a.frame (a.timeline N) n) := by
  obtain ⟨X,Y,hz,hq⟩ := a.certifyFields hc hp
  have h := a.passed hp
  refine ⟨X,Y,hz,fun n hn => ?_⟩
  rw [frame_eq]
  exact ⟨(hq n hn).1,a.valid hc h hz hn,(hq n hn).2,a.energy_eq hc n,
    a.external_eq hc h hn,a.balance hc h hn⟩

end Archive

end Kasumi.Grid.Integer.Sparse

end

#print axioms Kasumi.Grid.Integer.Sparse.le_peak
#print axioms Kasumi.Grid.Integer.Sparse.deviation_bound
#print axioms Kasumi.Grid.Integer.Sparse.Model.component
#print axioms Kasumi.Grid.Integer.Sparse.Archive.velocity_gap
#print axioms Kasumi.Grid.Integer.Sparse.Archive.displacement_gap
#print axioms Kasumi.Grid.Integer.Sparse.Archive.elapsed
#print axioms Kasumi.Grid.Integer.Sparse.Archive.covers
#print axioms Kasumi.Grid.Integer.Sparse.Archive.certifyFields
#print axioms Kasumi.Grid.Integer.Sparse.Archive.energy_eq
#print axioms Kasumi.Grid.Integer.Sparse.Archive.external_eq
#print axioms Kasumi.Grid.Integer.Sparse.Archive.balance
#print axioms Kasumi.Grid.Integer.Sparse.Archive.frame_eq
#print axioms Kasumi.Grid.Integer.Sparse.Archive.integrated
