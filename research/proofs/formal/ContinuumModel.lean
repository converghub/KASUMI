import EulerRay
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Option

/-! A field on a single four-dimensional domain. All coordinate sections
are restrictions of that same field. The resistance is read from the
current state. Label 0 is gas, 1 liquid and 2 a dispersed solid. -/
noncomputable section
namespace Kasumi.Continuum
open Finset EulerRay NormalTrace PhaseDrag StiffPhase

abbrev D := Fin 3
abbrev X := D → ℝ
abbrev Q := D → State D
abbrev Field := ℝ → X → Q
abbrev Medium := D → EOS
abbrev Closure := ℝ → ℝ → ℝ
abbrev Slot := Option D

def axis : Slot → Axis D
  | none => time D
  | some b => ⟨fun a => if a=b then 1 else 0, 0⟩

def coord (t : ℝ) (x : X) : Slot → ℝ
  | none => t
  | some b => x b

def restrict (u : Field) (t : ℝ) (x : X) : Slot → ℝ → Q
  | none => fun s => u s x
  | some b => fun s => u t (Function.update x b s)

theorem trace_eq (u : Field) (t : ℝ) (x : X) (b : Slot) :
    restrict u t x b (coord t x b) = u t x := by
  cases b <;> simp [restrict,coord]

def temperatureGap (g : Medium) (q : Q) := (EulerRay.temp g q 0 - EulerRay.temp g q 1)/2
def speedGap (q : Q) := Real.sqrt (dist2 (vel q) 0 2)/2
def dragLaw (g : Medium) (K : Closure) (q : Q) (_ _ : D) :=
  K (temperatureGap g q) (speedGap q)/2
def exchangeLaw (_ _ : D) := (1:ℝ)/3

structure Balance (g : Medium) (K : Closure) (u : Field) (t : ℝ) (x : X)
    (r : Slot → D → Rates D) : Prop where
  conservative : At g axis (u t x) (dragLaw g K (u t x)) exchangeLaw r
  derivatives : ∀ b i, Along (g i) (axis b) (fun s => restrict u t x b s i)
    (coord t x b) (r b i)
  primitive : ∀ b i,
    DifferentiableAt ℝ (fun s => (restrict u t x b s i).ρ) (coord t x b) ∧
    DifferentiableAt ℝ (fun s => (restrict u t x b s i).p) (coord t x b)

def Solves (g : Medium) (K : Closure) (u : Field) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ x : X, ∃ r, Balance g K u t x r

def massOf (i : D) : ℝ := if i = 2 then 2 else 1
def side (i : D) : ℝ := if i = 2 then -1 else 1
def offset (i : D) : ℝ := if i = 0 then 1 else if i = 1 then -1 else 0
def thermal (d w : ℝ) (i : D) := 2 + (1-w^2)/2 + offset i * d

theorem mass_pos (i : D) : 0 < massOf i := by unfold massOf; split <;> norm_num

theorem side_sq (i : D) : side i ^ 2 = 1 := by unfold side; split <;> norm_num

theorem thermal_pos {d w : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hw : 0 < w) (hw1 : w ≤ d)
    (i : D) : 0 < thermal d w i := by
  have hw2 : w^2 ≤ 1 := by nlinarith [hw1.trans hd1]
  unfold thermal offset
  split_ifs <;> linarith

/-- The fallback makes the field total off the time half-line. -/
def keep (T : ℝ) := if 0 < T then T else 1

theorem keep_pos (T : ℝ) : 0 < keep T := by unfold keep; split <;> first | assumption | exact one_pos

theorem keep_rate {T : ℝ → ℝ} {v t : ℝ} (h : HasDerivAt T v t) (hp : 0 < T t) :
    HasDerivAt (fun s => keep (T s)) v t := by
  apply h.congr_of_eventuallyEq
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds hp)] with y hy
  exact if_pos hy

def state (e : EOS) (i : D) (n : X) (T s : ℝ) : State D :=
  ⟨massOf i,(e.γ-1)*massOf i*keep T,fun a => n a*s,mass_pos i,
    mul_pos (mul_pos (sub_pos.mpr e.exponent) (mass_pos i)) (keep_pos _)⟩

def packet (g : Medium) (n : X) (B d w : ℝ) (i : D) : State D :=
  state (g i) i n (thermal d w i) (B + side i*w)

def unit (n : X) : Prop := (∑ a, n a^2) = 1

theorem norm_sq {n : X} (hn : unit n) (s : ℝ) :
    (∑ a, (n a * s)^2) = s^2 := by
  simp only [mul_pow,←sum_mul,show (∑ a, n a^2) = 1 from hn,one_mul]

theorem temperatures {g : Medium} (hc : ∀ i, (g i).cv = 1) (n : X) (B d w : ℝ)
    (hp : ∀ i, 0 < thermal d w i) :
    EulerRay.temp g (packet g n B d w) = thermal d w := by
  funext i
  have h := mul_pos (sub_pos.mpr (g i).exponent) (mass_pos i)
  simp only [EulerRay.temp,packet,state,keep,if_pos (hp i),hc,div_one]
  exact mul_div_cancel_left₀ _ h.ne'

theorem speed {n : X} (hn : unit n) (g : Medium) (B d w : ℝ) (hw : 0 < w) :
    speedGap (packet g n B d w) = w := by
  have he : dist2 (vel (packet g n B d w)) 0 2 = (2*w)^2 := by
    rw [← norm_sq hn (2*w)]
    apply sum_congr rfl
    intro a _
    norm_num [Fin.ext_iff,vel,packet,state,side]
    ring
  rw [speedGap,he,Real.sqrt_sq (by positivity)]
  ring

theorem read_law {n : X} (hn : unit n) {g : Medium} (hc : ∀ i, (g i).cv = 1)
    (K : Closure) (B d w : ℝ) (hw : 0 < w) (hp : ∀ i, 0 < thermal d w i) :
    dragLaw g K (packet g n B d w) = fun _ _ => K d w/2 := by
  have he : temperatureGap g (packet g n B d w) = d := by
    rw [temperatureGap,temperatures hc n B d w hp]
    norm_num [Fin.ext_iff,thermal,offset]
  funext i j
  rw [dragLaw,he,speed hn g B d w hw]

theorem traction (g : Medium) (n : X) (B d w k : ℝ) (i a : D) :
    force (vel (packet g n B d w)) (fun _ _ => k/2) i a =
      massOf i * n a * side i * (k*w) := by
  fin_cases i <;> norm_num [Fin.ext_iff,force,lap,Fin.sum_univ_three,vel,packet,state,side,massOf] <;> ring

theorem thermal_flux (d w : ℝ) (i : D) :
    lap exchangeLaw (thermal d w) i = massOf i * offset i * d := by
  have h0 : offset 0 = 1 := rfl
  have h1 : offset 1 = -1 := rfl
  have h2 : offset 2 = 0 := rfl
  fin_cases i <;> norm_num [lap,Fin.sum_univ_three,exchangeLaw,thermal,h0,h1,h2,
    show offset ⟨2,by decide⟩ = 0 from rfl, massOf, Fin.ext_iff] <;> ring

theorem distance {n : X} (hn : unit n) (g : Medium) (B d w : ℝ) (i j : D) :
    dist2 (vel (packet g n B d w)) i j = ((side i-side j)*w)^2 := by
  rw [← norm_sq hn ((side i-side j)*w)]
  apply sum_congr rfl
  intro a _
  simp only [vel,packet,state]
  ring

theorem heating {n : X} (hn : unit n) (g : Medium) (B d w k : ℝ) (i : D) :
    heat (vel (packet g n B d w)) (fun _ _ => k/2) i =
      massOf i * k * w^2 := by
  simp only [heat,distance hn]
  fin_cases i <;> norm_num [Fin.ext_iff,Fin.sum_univ_three,side,massOf] <;> ring

theorem friction_power {n : X} (hn : unit n) (g : Medium) (B d w k : ℝ) (i : D) :
    PhaseAffine.dot (packet g n B d w i).v
        (force (vel (packet g n B d w)) (fun _ _ => k/2) i) =
      massOf i * (B+side i*w) * side i * (k*w) := by
  unfold PhaseAffine.dot
  simp only [traction]
  conv_rhs => rw [← one_mul (massOf i), ← show (∑ a, n a^2) = 1 from hn]
  simp only [sum_mul]
  apply sum_congr rfl
  intro a _
  simp only [packet,state]
  ring

end Kasumi.Continuum
#print axioms Kasumi.Continuum.trace_eq
#print axioms Kasumi.Continuum.mass_pos
#print axioms Kasumi.Continuum.side_sq
#print axioms Kasumi.Continuum.thermal_pos
#print axioms Kasumi.Continuum.keep_pos
#print axioms Kasumi.Continuum.keep_rate
#print axioms Kasumi.Continuum.norm_sq
#print axioms Kasumi.Continuum.temperatures
#print axioms Kasumi.Continuum.speed
#print axioms Kasumi.Continuum.read_law
#print axioms Kasumi.Continuum.traction
#print axioms Kasumi.Continuum.thermal_flux
#print axioms Kasumi.Continuum.distance
#print axioms Kasumi.Continuum.heating
#print axioms Kasumi.Continuum.friction_power
