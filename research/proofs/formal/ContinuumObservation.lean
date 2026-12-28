import ContinuumReduction

/-! Even full histories of mixture conserved densities and all spatial
velocity derivatives can miss the heat. No phase-resolved velocity
differences at positive times are included in this observation. -/
noncomputable section
namespace Kasumi.Continuum
open Finset EulerRay SlipClock Set

def momentum (q : Q) (a : D) := ∑ i, (q i).ρ * (q i).v a
def totalE (g : Medium) (q : Q) := ∑ i, FrontHeat.E (g i) (q i)

theorem momentum_eq (g : Medium) (n : X) (B z w : ℝ) (a : D) :
    momentum (packet g n B z w) a = 4*n a*B := by
  norm_num [momentum,Fin.sum_univ_three,packet,state,massOf,side,Fin.ext_iff]
  ring

theorem energy_sum (g : Medium) {n : X} (hn : unit n) (B z w : ℝ)
    (hp : ∀ i, 0 < thermal z w i) :
    totalE g (packet g n B z w) =
      10 + 2*B^2 + ∑ i, ((g i).pInf + massOf i*(g i).q) := by
  have hT : ∀ i, keep (thermal z w i) = thermal z w i := fun i => if_pos (hp i)
  simp only [totalE,packet,energy_eq hn,densityE,hT]
  have h0 : offset 0 = 1 := rfl
  have h1 : offset 1 = -1 := rfl
  have h2 : offset 2 = 0 := rfl
  norm_num [Fin.sum_univ_three,massOf,side,thermal,h0,h1,h2,Fin.ext_iff]
  ring

theorem internal_sum (g : Medium) (n : X) (B z w : ℝ)
    (hp : ∀ i, 0 < thermal z w i) :
    totalU g (packet g n B z w) =
      8 + accumulated w + ∑ i, ((g i).pInf + massOf i*(g i).q) := by
  have e (i : D) : FrontHeat.U (g i) (packet g n B z w i) =
      massOf i * thermal z w i + (g i).pInf + massOf i * (g i).q := by
    have h := sub_pos.mpr (g i).exponent
    simp only [FrontHeat.U,packet,state,keep,if_pos (hp i)]
    field_simp
    ring
  simp only [totalU,e]
  have h0 : offset 0 = 1 := rfl
  have h1 : offset 1 = -1 := rfl
  have h2 : offset 2 = 0 := rfl
  norm_num [Fin.sum_univ_three,massOf,thermal,h0,h1,h2,Fin.ext_iff,accumulated]
  ring

theorem increment {g : Medium} (hc : ∀ i, (g i).cv = 1) (M : ℝ)
    {K : Closure} (hk : Continuous (fun p : ℝ × ℝ => K p.1 p.2))
    {w : ℝ → ℝ} (hm : Mode K w) {T : ℝ} (hT : 0 ≤ T) (x : X) :
    totalU g (solution g M w T x) - totalU g (solution g M w 0 x) =
      heat g K (solution g M w) T x := by
  have hp (t : ℝ) (ht : 0 ≤ t) :=
    thermal_pos (d_pos t) (d_le t ht) (hm.positive t ht) (hm.bounded t ht)
  rw [measured hc M hk hm hT]
  unfold solution flow
  rw [internal_sum g _ _ _ _ (hp T hT),internal_sum g _ _ _ _ (hp 0 le_rfl),hm.initial]
  unfold accumulated
  ring

structure Readout where
  density : D → ℝ
  impulse : X
  energy : ℝ
  jac : D → D → D → ℝ

def monitor (g : Medium) (u : Field) (t : ℝ) (x : X) : Readout :=
  ⟨fun i => (u t x i).ρ,momentum (u t x),totalE g (u t x),fun i a b =>
    deriv (fun y => (u t (Function.update x b y) i).v a) (x b)⟩

theorem hidden (g : Medium) (M : ℝ) {w v : ℝ → ℝ} {K L : Closure}
    (ha : Mode K w) (hb : Mode L v) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    monitor g (solution g M w) t x = monitor g (solution g M v) t x := by
  have hp := thermal_pos (d_pos t) (d_le t ht) (ha.positive t ht) (ha.bounded t ht)
  have hq := thermal_pos (d_pos t) (d_le t ht) (hb.positive t ht) (hb.bounded t ht)
  unfold monitor solution
  congr 1
  · funext a
    simp only [flow,momentum_eq]
  · unfold flow
    rw [energy_sum g direction_unit _ _ _ hp,energy_sum g direction_unit _ _ _ hq]
  funext i a b
  rw [derivative_v (shear _),derivative_v (shear _)]

theorem same_past (g : Medium) (M : ℝ) {τ t : ℝ} (ht : t ≤ τ) :
    solution g M (slip (d τ)) t = solution g M (slip 0) t := by
  have ha : d τ ≤ d t := Real.exp_le_exp.mpr (neg_le_neg ht)
  funext x
  simp only [solution,flow,delayed _ _ ha,delayed 0 t (d_pos t).le]

theorem separate {g : Medium} (hc : ∀ i, (g i).cv = 1) (M : ℝ)
    {τ t : ℝ} (hτ : 0 ≤ τ) (ht : τ < t) (x : X) :
    heat g gain (solution g M (slip 0)) t x <
      heat g gain (solution g M (slip (d τ))) t x := by
  have h := (hτ.trans ht.le)
  rw [measured hc M gain_cont (clock_mode zero_le_one) h,
    measured hc M gain_cont (clock_mode (d_le τ hτ)) h]
  have hd : d t < d τ := Real.exp_lt_exp.mpr (neg_lt_neg ht)
  have hm : slip (d τ) t < slip 0 t := by
    rw [delayed 0 t (d_pos t).le,slip,max_eq_left (sub_nonneg.mpr hd.le)]
    exact div_lt_self (d_pos t) (lt_add_of_pos_right _ (sq_pos_of_pos (sub_pos.mpr hd)))
  unfold accumulated
  nlinarith [slip_pos (d τ) t]

end Kasumi.Continuum
#print axioms Kasumi.Continuum.momentum_eq
#print axioms Kasumi.Continuum.energy_sum
#print axioms Kasumi.Continuum.internal_sum
#print axioms Kasumi.Continuum.increment
#print axioms Kasumi.Continuum.hidden
#print axioms Kasumi.Continuum.same_past
#print axioms Kasumi.Continuum.separate
