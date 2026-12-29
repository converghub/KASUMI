import ContinuumFlux
import ContinuumEntropy
import SlipClock

/-! The scalar clock generates a family of fields. The coefficients
are functions of the measured state; no time-dependent forcing is used. -/
noncomputable section
namespace Kasumi.Continuum
open Finset EulerRay PhaseDrag SlipClock

structure Mode (K : Closure) (w : ℝ → ℝ) : Prop where
  lower : ∀ x y, 1 ≤ K x y
  initial : w 0 = 1
  positive : ∀ t, 0 ≤ t → 0 < w t
  bounded : ∀ t, 0 ≤ t → w t ≤ d t
  rate : ∀ t, 0 ≤ t → HasDerivAt w (-(K (d t) (w t))*w t) t

theorem clock_mode {c : ℝ} (hc : c ≤ 1) : Mode gain (slip c) :=
  ⟨gain_ge,slip_zero c hc,fun t _ => slip_pos c t,
   fun t _ => slip_le c t,fun t _ => slip_rate c t⟩

structure Shear (n : X) (B : X → ℝ) (G : X → X) : Prop where
  normal : unit n
  line : ∀ x b, HasDerivAt (fun v => B (Function.update x b v)) (G x b) (x b)
  flat : ∀ x, (∑ b, n b * G x b) = 0

def flow (g : Medium) (n : X) (B : X → ℝ) (w : ℝ → ℝ) : Field :=
  fun t x => packet g n (B x) (d t) (w t)

def jet (g : Medium) (n : X) (B : ℝ) (G : X) (z w k : ℝ) : Slot → D → Rates D
  | none, i => temporalRate i n (B+side i*w) (k*w^2-offset i*z) (side i*(-k*w))
  | some b, i => spaceRate (g i) i n (thermal z w i) (B+side i*w) b (G b)

theorem transport_zero (g : Medium) (n : X) (B : ℝ) (G : X) (z w k : ℝ)
    (h : (∑ b, n b*G b) = 0) (i : D) :
    let r := jet g n B G z w k
    (∑ b : D, (r (some b) i).dm) = 0 ∧
    (∀ a, (∑ b : D, (r (some b) i).dp a) = 0) ∧
    (∑ b : D, (r (some b) i).dE) = 0 := by
  simp only [jet,spaceRate,←mul_sum,h,mul_zero,and_self,implies_true]

variable {g : Medium} {n : X} {B : X → ℝ} {G : X → X} {K : Closure} {w : ℝ → ℝ}

theorem algebra (hc : ∀ i, (g i).cv = 1) (hs : Shear n B G) (hm : Mode K w)
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    At g axis (flow g n B w t x) (dragLaw g K (flow g n B w t x)) exchangeLaw
      (jet g n (B x) (G x) (d t) (w t) (K (d t) (w t))) := by
  have hp := thermal_pos (d_pos t) (d_le t ht) (hm.positive t ht) (hm.bounded t ht)
  have hz := transport_zero g n (B x) (G x) (d t) (w t) (K (d t) (w t)) (hs.flat x)
  rw [flow,read_law hs.normal hc K _ _ _ (hm.positive t ht) hp]
  refine ⟨⟨fun _ _ => rfl, fun _ _ => half_pos (lt_of_lt_of_le one_pos (hm.lower _ _)) |>.le⟩,
    ⟨fun _ _ => rfl, fun _ _ => by norm_num [exchangeLaw]⟩,?_,?_,?_⟩
  · intro i
    rw [Fintype.sum_option,(hz i).1]
    exact add_zero _
  · intro i a
    rw [Fintype.sum_option,(hz i).2.1,traction]
    simp only [jet,temporalRate]
    ring
  intro i
  rw [Fintype.sum_option,(hz i).2.2,heating hs.normal,friction_power hs.normal,
      temperatures hc n _ _ _ hp,thermal_flux]
  simp only [jet,temporalRate]
  ring

theorem temperature_rate (hm : Mode K w) {t : ℝ} (ht : 0 ≤ t) (i : D) :
    HasDerivAt (fun r => thermal (d r) (w r) i)
      (K (d t) (w t)*w t^2 - offset i*d t) t := by
  have h := (((((hm.rate t ht).pow 2).const_sub 1).div_const 2).const_add 2).add
    ((d_rate t).const_mul (offset i))
  convert h using 1
  norm_num
  ring

theorem pointwise (hc : ∀ i, (g i).cv = 1) (hs : Shear n B G) (hm : Mode K w)
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    Balance g K (flow g n B w) t x
      (jet g n (B x) (G x) (d t) (w t) (K (d t) (w t))) := by
  have hp := thermal_pos (d_pos t) (d_le t ht) (hm.positive t ht) (hm.bounded t ht)
  refine ⟨algebra hc hs hm ht x,?_,?_⟩
  · rintro (_|b) i
    · exact time_line hs.normal (g i) i (temperature_rate hm ht i)
        (((hm.rate t ht).const_mul (side i)).const_add (B x)) (hp i)
    have h := space_line hs.normal (g i) i b (thermal (d t) (w t) i)
      ((hs.line x b).add_const (side i*w t))
    simp only [Function.update_eq_self] at h
    exact h
  rintro (_|b) i
  · exact ⟨differentiableAt_const _,((keep_rate (temperature_rate hm ht i) (hp i)).const_mul
      (((g i).γ-1)*massOf i)).differentiableAt⟩
  exact ⟨differentiableAt_const _,differentiableAt_const _⟩

theorem solves (hc : ∀ i, (g i).cv = 1) (hs : Shear n B G) (hm : Mode K w) :
    Solves g K (flow g n B w) :=
  fun _ ht x => ⟨_,pointwise hc hs hm ht x⟩

def heatRate (g : Medium) (K : Closure) (q : Q) := friction q (dragLaw g K q)

theorem rate_eq (hc : ∀ i, (g i).cv = 1) (hs : Shear n B G) (hm : Mode K w)
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    heatRate g K (flow g n B w t x) = 4 * K (d t) (w t) * w t ^ 2 := by
  have hp := thermal_pos (d_pos t) (d_le t ht) (hm.positive t ht) (hm.bounded t ht)
  rw [heatRate,flow,read_law hs.normal hc K _ _ _ (hm.positive t ht) hp,friction]
  simp only [heating hs.normal]
  norm_num [Fin.sum_univ_three,massOf,Fin.ext_iff]
  ring

def entropyDiv (g : Medium) (u : Field) (t : ℝ) (x : X) (i : D) :=
  ∑ b, deriv (fun s => ContinuumEntropy.current (g i) (axis b)
    (restrict u t x b s i)) (coord t x b)

theorem strict_second_law (hc : ∀ i, (g i).cv = 1) (hs : Shear n B G) (hm : Mode K w)
    {t : ℝ} (ht : 0 ≤ t) (x : X) : 0 < ∑ i, entropyDiv g (flow g n B w) t x i := by
  have e := pointwise hc hs hm ht x
  have hu := (ContinuumEntropy.balance e.conservative (trace_eq _ _ _) e.derivatives e.primitive).1
  unfold entropyDiv
  simp_rw [hu]
  apply ContinuumEntropy.strict g e.conservative.drag e.conservative.exchange
  change 0 < heatRate g K _
  rw [rate_eq hc hs hm ht x]
  have hK := lt_of_lt_of_le one_pos (hm.lower (d t) (w t))
  have hw := hm.positive t ht
  positivity

end Kasumi.Continuum
#print axioms Kasumi.Continuum.clock_mode
#print axioms Kasumi.Continuum.transport_zero
#print axioms Kasumi.Continuum.algebra
#print axioms Kasumi.Continuum.temperature_rate
#print axioms Kasumi.Continuum.pointwise
#print axioms Kasumi.Continuum.solves
#print axioms Kasumi.Continuum.rate_eq
#print axioms Kasumi.Continuum.strict_second_law
