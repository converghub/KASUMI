import ContinuumObservation

/-! Identification from complete mixture data and a known initial state.
An oracle may use arbitrary functions of these data, even future readings. -/
noncomputable section
namespace Kasumi.Continuum
open SlipClock ContinuumSelect Set

def when := Real.log 2
theorem when_pos : 0 < when := Real.log_pos (by norm_num)
theorem half : d when = 1/2 := by rw [d,when,Real.exp_neg,Real.exp_log (by norm_num),one_div]

def input (g : Medium) (u : Field) :=
  (u 0, fun t : Set.Ici (0:ℝ) => monitor g u t.val)

theorem input_eq (g : Medium) (M : ℝ) {w v : ℝ → ℝ} {K L : Closure}
    (ha : Mode K w) (hb : Mode L v) :
    input g (solution g M w) = input g (solution g M v) := by
  unfold input
  congr 1
  · funext x
    simp only [solution,flow,ha.initial,hb.initial]
  funext t x
  exact hidden g M ha hb t.property x

theorem endpoints {g : Medium} (hc : ∀ i, (g i).cv = 1) (M : ℝ) (x : X) :
    heat g gain (solution g M (slip 0)) when x = 3/2 ∧
    heat g gain (solution g M (slip 1)) when x = 42/25 := by
  rw [measured hc M gain_cont (clock_mode zero_le_one) when_pos.le,
    measured hc M gain_cont (clock_mode le_rfl) when_pos.le]
  norm_num [slip,half,accumulated]

theorem envelope {g : Medium} (hc : ∀ i, (g i).cv = 1) (M : ℝ) (x : X)
    {w : ℝ → ℝ} (hm : Mode gain w) :
    |heat g gain (solution g M w) when x - 159/100| ≤ 9/100 := by
  rw [measured hc M gain_cont hm when_pos.le]
  have hw : Solution w when := solution_of_rate hm.initial fun s hs => hm.rate s hs.1
  have hb := bounds hw (right_mem_Icc.mpr when_pos.le)
  norm_num [slip,half] at hb
  rw [abs_le]
  unfold accumulated
  constructor <;> nlinarith [hb.1,hb.2]

abbrev Observer := (X → Q) × (Set.Ici (0:ℝ) → X → Readout) → ℝ

def Valid (g : Medium) (M : ℝ) (x : X) (A : Observer) (r : ℝ) :=
  ∀ w : ℝ → ℝ, Mode gain w →
    |heat g gain (solution g M w) when x - A (input g (solution g M w))| ≤ r

theorem minimax {g : Medium} (hc : ∀ i, (g i).cv = 1) (M : ℝ) (x : X) (r : ℝ) :
    (∃ A, Valid g M x A r) ↔ 9/100 ≤ r := by
  constructor
  · rintro ⟨A,hA⟩
    have a := hA _ (clock_mode zero_le_one)
    have b := hA _ (clock_mode (c:=1) le_rfl)
    rw [(endpoints hc M x).1,input_eq g M (clock_mode zero_le_one)
      (clock_mode (c:=1) le_rfl),abs_le] at a
    rw [(endpoints hc M x).2,abs_le] at b
    linarith only [a.1,b.2]
  intro h
  exact ⟨fun _ => 159/100,fun _ hm => (envelope hc M x hm).trans h⟩

theorem slow_mode {ε : ℝ} (he : 0 < ε) : Mode (slow ε) d :=
  ⟨slow_ge ε,d_zero,fun t _ => d_pos t,fun _ _ => le_rfl,fun t _ => slow_rate ε t he⟩

theorem fast_mode {ε : ℝ} (he : 0 < ε) : Mode (fast ε) (branch ε) :=
  ⟨fast_ge ε,branch_zero ε,fun t ht => branch_pos ε t he ht,
   fun t ht => branch_le ε t he ht,fun t ht => branch_rate ε t he ht⟩

theorem selection {g : Medium} (hc : ∀ i, (g i).cv = 1) (M : ℝ) (x : X)
    {ε : ℝ} (he : 0 < ε) :
    Solves g (slow ε) (solution g M d) ∧
    Solves g (fast ε) (solution g M (branch ε)) ∧
    input g (solution g M d) = input g (solution g M (branch ε)) ∧
    9/50 ≤ heat g (fast ε) (solution g M (branch ε)) when x -
      heat g (slow ε) (solution g M d) when x := by
  refine ⟨solves hc (shear _) (slow_mode he), solves hc (shear _) (fast_mode he),
    input_eq g M (slow_mode he) (fast_mode he),?_⟩
  rw [measured hc M (by unfold fast; fun_prop) (fast_mode he) when_pos.le,
      measured hc M (by unfold slow; fun_prop) (slow_mode he) when_pos.le]
  exact heat_separation ε he

end Kasumi.Continuum
#print axioms Kasumi.Continuum.when_pos
#print axioms Kasumi.Continuum.half
#print axioms Kasumi.Continuum.input_eq
#print axioms Kasumi.Continuum.endpoints
#print axioms Kasumi.Continuum.envelope
#print axioms Kasumi.Continuum.minimax
#print axioms Kasumi.Continuum.slow_mode
#print axioms Kasumi.Continuum.fast_mode
#print axioms Kasumi.Continuum.selection
