import grid_series
import grid_continuum
import grid_forcing

/-! A finite check of initial conditions, inter-step linkage, force projection and integer residual coverage on one stored trajectory. -/
noncomputable section

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident

/-- Extra precision for the time reconstruction is independent of the
precision used to round upward in the error estimate. -/
structure Settings where
  degree : ℕ
  amp : ℤ
  bits : ℕ

structure Motion where
  D : Array ℤ
  V : Array ℤ
  W : Array ℤ

/-- The first coefficient of the extra terminal element records the
endpoint. Coefficients of higher degree there are never used. -/
structure Track (m : Model) (u : Units) (K : ℕ) where
  beam : Beam m.Line (Fin K) u
  step : ℕ → Series

structure Archive (m : Model) (u : Units) (K : ℕ) where
  settings : Settings
  target : Track m u K
  alternative : Option (Track m u K)
  motion : ℕ → Motion

variable {m : Model} {u : Units} {K : ℕ}

def amplify (a : ℤ) (x : Array ℤ) : Array ℤ := x.map (a * ·)

def finish (n d : ℕ) (cs : Array (Array ℤ)) : Array ℤ :=
  Array.ofFn fun i : Fin n => total fun j : Fin (d+1) => get (term cs j) i

theorem finish_eq (n d : ℕ) (cs : Array (Array ℤ)) (i : Fin n) :
    vector n (finish n d cs) i =
      ∑ j ∈ Finset.range (d+1), vector n (term cs j) i := by
  rw [finish,vector_ofFn,total_eq]
  exact Fin.sum_univ_eq_sum_range (fun j => vector n (term cs j) i) (d+1)

theorem amplify_eq (n : ℕ) (a : ℤ) (x : Array ℤ) (i : Fin n) :
    vector n (amplify a x) i = a * vector n x i := by
  simp only [vector,amplify,get,Array.getD,Array.size_map]
  split
  · simp
  simp

theorem cast_initial (n : ℕ) (s a : ℤ) (ha : 0 < a) (x : Array ℤ) :
    scaled (s*a) (vector n (amplify a x)) = scaled s (vector n x) := by
  funext i
  simp only [scaled,amplify_eq,Int.cast_mul]
  have z : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [mul_comm (s:ℝ),mul_div_mul_left _ _ z]

theorem cast_sum (n d : ℕ) (s : ℤ) (cs : Array (Array ℤ)) :
    scaled s (vector n (finish n d cs)) =
      ∑ j ∈ Finset.range (d+1), scaled s (vector n (term cs j)) := by
  funext i
  simp only [scaled, finish_eq,Int.cast_sum,Finset.sum_apply,Finset.sum_div]

namespace Track
variable (t : Track m u K)

def starts (a : ℤ) (x : Motion) : Bool :=
  term (t.step 0).D 0 == amplify a x.D && term (t.step 0).V 0 == amplify a x.V

def links (d i : ℕ) : Bool :=
  term (t.step (i+1)).D 0 == finish m.m2.size d (t.step i).D &&
  term (t.step (i+1)).V 0 == finish m.m2.size d (t.step i).V

noncomputable def program (hc : m.check = true) (c : Settings) : Program m.Col where
  poly i := m.curveCoeff (t.step i) c.amp hc
  left i := (m.dense hc).endpoint (m.seriesF (t.step i))
  right i := (m.dense hc).endpoint (m.seriesG (t.step i))
  pay i := (m.evaluate (t.step i) c.degree c.amp c.bits).cost

end Track

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}
namespace Track
variable (t : Track m u K) (hc : m.check = true) (c : Settings)

theorem first_eq {x : Motion} (ha : 0 < c.amp) (hs : t.starts c.amp x = true) :
    (t.program hc c).poly 0 0 =
      (m.dense hc).old (m.data ⟨x.D,x.V,x.W,(t.step 0).F,(t.step 0).G⟩) := by
  simp only [starts,Bool.and_eq_true,beq_iff_eq] at hs
  simp only [program,Model.curveCoeff,Integer.Model.coefficient,Model.seriesD,Model.seriesV,
    hs.1,hs.2,cast_initial _ _ _ ha,Integer.Model.old, Model.data,
    mul_comm (m.dense hc).T (m.dense hc).S]

theorem linked (hs : t.links c.degree n = true) :
    (t.program hc c).poly (n+1) 0 =
      ∑ j ∈ Finset.range (c.degree+1), (t.program hc c).poly n j := by
  simp only [links,Bool.and_eq_true,beq_iff_eq] at hs
  apply Prod.ext <;> simp only [program,Model.curveCoeff,Integer.Model.coefficient, Model.seriesD,
    Model.seriesV,hs.1,hs.2,cast_sum,Prod.fst_sum,Prod.snd_sum]

def stepValid (i : ℕ) : Bool :=
  m.seriesCheck (t.step i) c.degree && t.links c.degree i &&
  ((t.step i).F == m.beamForce t.beam i && (t.step i).G == m.beamForce t.beam (i+1))

noncomputable def experiment : Experiment m.Col m.Line (Fin K) u :=
  ⟨t.beam,t.program hc c⟩

variable {c}

structure Pass (c : Settings) (x : Motion) (N : ℕ) : Prop where
  initial : t.starts c.amp x = true
  steps : ∀ i < N, t.stepValid c i = true

variable {x : Motion}

theorem good (hp : t.Pass c x N) (hi : n < N) :
    m.seriesCheck (t.step n) c.degree = true ∧ t.links c.degree n = true ∧
    (t.step n).F = m.beamForce t.beam n ∧ (t.step n).G = m.beamForce t.beam (n+1) := by
  simpa only [stepValid,Bool.and_eq_true,beq_iff_eq,and_assoc] using hp.steps n hi

theorem checked (hp : t.Pass c x N) (ha : 0 < c.amp) (hs : m.S = u.V) (hl : m.L = u.n^3) :
    (t.experiment hc c).Checked (m.dense hc).mesh (m.dense hc).h c.degree N
      ((m.dense hc).old (m.data ⟨x.D,x.V,x.W,(t.step 0).F,(t.step 0).G⟩)) := by
  refine ⟨⟨t.first_eq hc c ha hp.initial,fun i hi => m.beyond _ _ _ hc (t.good hp hi).1,
    fun i hi => t.linked hc c (t.good hp hi).2.1,fun i hi => m.exactMotion _ _ _ hc (t.good hp hi).1,
    fun i hi => m.cost_le _ _ _ _ hc (t.good hp hi).1 ha⟩,?_,?_⟩
  · intro i hi
    simp only [experiment,program,Model.seriesF,(t.good hp hi).2.2.1,Model.beamForce_eq m _ _ hc hs hl]
  · intro i hi
    simp only [experiment,program,Model.seriesG,(t.good hp hi).2.2.2,Model.beamForce_eq m _ _ hc hs hl]

end Track

end Kasumi.Grid.Integer.Sparse

namespace Kasumi.Grid.Integer.Sparse
open Mesh Mesh.History Incident
variable {m : Model} {u : Units} {K N n : ℕ}
namespace Archive
variable (a : Archive m u K)

def selected : Track m u K := a.alternative.getD a.target

def input (i : ℕ) : Input :=
  let f := a.selected.step i
  let x := a.motion i
  ⟨x.D,x.V,x.W,f.F,f.G⟩

def initial : Bool :=
  (decide (0 < a.settings.amp ∧ 1 ≤ a.settings.degree ∧
    m.T = u.T ∧ m.S = u.V ∧ m.L = u.n^3)) &&
    (a.target.starts a.settings.amp (a.motion 0) &&
      a.selected.starts a.settings.amp (a.motion 0))

def checkStage (i : ℕ) : Bool :=
  let y := m.run (a.input i)
  let b := a.motion (i+1)
  m.accept (a.input i) && (b.D == y.D && b.V == y.V) &&
    (a.target.stepValid a.settings i && a.selected.stepValid a.settings i)

/-- In addition to this finite check, verify the common mesh once. -/
def check (N : ℕ) : Bool := a.initial && (Array.range N).all a.checkStage

structure Passed (N : ℕ) : Prop where
  amp : 0 < a.settings.amp
  degree : 1 ≤ a.settings.degree
  time : m.T = u.T
  velocity : m.S = u.V
  volume : m.L = u.n^3
  chain : m.Chain a.input N
  high : a.target.Pass a.settings (a.motion 0) N
  low : a.selected.Pass a.settings (a.motion 0) N

theorem passed (h : a.check N = true) : a.Passed N := by
  simp only [check,initial,Bool.and_eq_true,decide_eq_true_eq,Array.all_eq_true,
    Array.getElem_range,checkStage,beq_iff_eq] at h
  simp only [Array.size_range] at h
  obtain ⟨⟨⟨hp,hd,ht,hv,hl⟩,h0,h1⟩,ok⟩ := h
  exact ⟨hp,hd,ht,hv,hl,⟨fun i hi => (ok i hi).1.1,fun i hi => (ok i hi).1.2.1,
    fun i hi => (ok i hi).1.2.2⟩,⟨h0,fun i hi => (ok i hi).2.1⟩,⟨h1,fun i hi => (ok i hi).2.2⟩⟩

variable (hc : m.check = true)

noncomputable def run : Run m.Col m.Line (Fin K) u where
  target := a.target.experiment hc a.settings
  chosen := a.selected.experiment hc a.settings
  step := (m.dense hc).h
  order := a.settings.degree
  states := m.nodes hc a.input
  cap i := m.cap a.input i a.settings.bits
  same := a.alternative.isNone

theorem mean : (a.run hc).chosen.run.mean = m.forcing hc a.input := by
  funext i j
  dsimp only [run, Track.experiment,Track.program,Program.mean,midpoint,Model.forcing,
    Integer.Model.meanForce,Integer.Model.endpoint,scaled,Model.seriesF, Model.seriesG,
    Model.data,input,Pi.add_apply]
  push_cast
  ring

theorem ready (hp : a.Passed N) : (a.run hc).Ready (m.dense hc).mesh N := by
  refine ⟨?_,hp.degree,
    a.target.checked hc hp.high hp.amp hp.velocity hp.volume,
    a.selected.checked hc hp.low hp.amp hp.velocity hp.volume,?_,
    m.kinematic hc a.input hp.chain,?_⟩
  · change 1 / (m.T:ℝ) = _
    rw [hp.time]
  · intro hs
    have he : a.alternative = none := Option.isNone_iff_eq_none.mp hs
    have eq : a.selected = a.target := by simp [selected,he]
    exact congrArg (fun v => v.experiment hc a.settings) eq
  · intro i hi
    rw [a.mean hc]
    exact (m.budget_eq hc a.input hp.chain i hi).le.trans
      (m.radius_upper hc a.input i a.settings.bits)

theorem solution (hp : a.Passed N) :
    ∃ X Y, (a.run hc).Certificate (m.dense hc).mesh N X Y :=
  Run.integrated _ (a.ready hc hp)

end Archive

end Kasumi.Grid.Integer.Sparse

end

#print axioms Kasumi.Grid.Integer.Sparse.finish_eq
#print axioms Kasumi.Grid.Integer.Sparse.amplify_eq
#print axioms Kasumi.Grid.Integer.Sparse.cast_initial
#print axioms Kasumi.Grid.Integer.Sparse.cast_sum
#print axioms Kasumi.Grid.Integer.Sparse.Track.first_eq
#print axioms Kasumi.Grid.Integer.Sparse.Track.linked
#print axioms Kasumi.Grid.Integer.Sparse.Track.good
#print axioms Kasumi.Grid.Integer.Sparse.Track.checked
#print axioms Kasumi.Grid.Integer.Sparse.Archive.passed
#print axioms Kasumi.Grid.Integer.Sparse.Archive.mean
#print axioms Kasumi.Grid.Integer.Sparse.Archive.ready
#print axioms Kasumi.Grid.Integer.Sparse.Archive.solution
