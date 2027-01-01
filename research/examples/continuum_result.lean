import continuum_transfer
import continuum_barrier
import continuum_ibvp
import continuum_sampling
import grid_solution

/-!
One entry point for the positive, negative, and transfer results. The
examples below instantiate a nonlinear law with no analytic input and
locate a failed hypothesis for unbounded smooth reconstruction classes.
-/
noncomputable section
namespace Kasumi.Continuum.Chamber
open Coupled General General.Thermal Exchange Validation Evolve Set

/-- Three-way conservative exchange, with rates quadratic in the energy
of the donor. The spatial factor freezes the wall, but not the interior. -/
def cycle : Law := fun x u i => beta x * (u (i+1)^2 - u i^2)

theorem cycle_data : Data cycle fixedData ∧ Wall cycle fixedData fixedData := by
  constructor
  · refine ⟨?_,?_,?_,contDiff_const,?_⟩
    · refine contDiff_pi.mpr fun i => ?_
      have v (j : Axis) : ContDiff ℝ 1 (fun z : X × Vec => z.2 j) :=
        (contDiff_apply ℝ ℝ j).comp contDiff_snd
      exact (beta_c1.comp contDiff_fst).mul (((v (i+1)).pow 2).sub ((v i).pow 2))
    · intro x _ u
      simp [cycle,Fin.sum_univ_succ]
      ring
    · intro x hx u _ i hi
      exact mul_nonneg (beta_bounds hx).1 (by rw [hi]; simpa using sq_nonneg (u (i+1)))
    · intro x _ _ i
      fin_cases i <;> norm_num [fixedData,datum]
  · intro x _ hl
    refine ⟨rfl,?_⟩
    intro t ht
    have hz : dynamics cycle x t (fixedData (line x t)) = 0 := by
      funext i
      simp only [dynamics,cycle,beta_line,beta_lateral hl,zero_mul,Pi.zero_apply]
    rw [hz]
    exact (hasDerivAt_const t datum).hasDerivWithinAt

/-- In particular this is a genuine changing energy field. The initial
gas rate at the centre is 15, and the total is 9 everywhere. -/
theorem cycle_solved :
    ∃ u, Prescribed cycle fixedData fixedData (install cycle u) ∧
      (problem cycle id).residual u = 0 ∧ derivative u (center 0) 0 = 15 ∧
      (∀ x ∈ box, (∀ i, 0 < u x i) ∧ (∑ i, u x i) = 9) ∧
      ∀ p, Prescribed cycle fixedData fixedData p → ∀ x ∈ box, ∀ i,
        values p x i = values (install cycle u) x i := by
  obtain ⟨u,hu,hp,hzero,_,hpos,huniq,_⟩ := complete cycle_data.1 cycle_data.2
  refine ⟨u,hp,hzero,?_,fun x hx => ⟨(hpos x hx).1,(hpos x hx).2.trans ?_⟩,huniq⟩
  · have h0 := General.Thermal.center_mem (t := 0) le_rfl zero_le_one
    rw [derivative,hu.rate _ h0 0,hu.initial _ h0 (by simp [General.Thermal.center])]
    norm_num [cycle,beta_center,fixedData,datum]
  · norm_num [fixedData,datum,Fin.sum_univ_succ]

/-- For a class containing every locally indistinguishable smooth
candidate, the compactness/closedness package cannot hold in a topology
that detects uniform deviations. This holds even with a unique solution. -/
theorem obstruction {B : Type} [MetricSpace B] {S : Set B} {v : B → Profile}
    (hc : ∀ x ∈ S, ContDiff ℝ 1 (v x)) (ht : ∀ x ∈ S, Trace (v x))
    (rich : ∀ q u, Sampled q u → ∃ x ∈ S, v x = u)
    (detect : IsOpen {x | ∀ z ∈ box, v x z 0 - fixedData z 0 < 1}) :
    ¬ Confined S (problem 0 v).residual := by
  intro conf
  have hb : Exchange.Balanced 0 := by simp [Exchange.Balanced]
  obtain ⟨q,hq⟩ := (open_target conf detect).mp (by
    intro x hx he
    have h : Prescribed 0 fixedData fixedData (install 0 (v x)) :=
      ⟨install_chamber hb (hc x hx) ((residual_zero_iff 0 v hb (hc x hx)).mp he),
        fun _ hz hi => ht x hx _ hz (.inl hi),fun _ hz hw => ht x hx _ hz (.inr hw)⟩
    intro z hz
    have eq : v x z = fixedData z := (zero_exchange.2 _ h).1 hz
    rw [eq,sub_self]
    exact zero_lt_one)
  obtain ⟨u,hs,pass,_,⟨z,hz,hgap⟩,_⟩ := failure q
  obtain ⟨x,hx,rfl⟩ := rich q u hs
  have hk : x ∈ TestSet.keep (problem 0 v).residual q := pass
  exact (hq ⟨hx,hk⟩ z hz).ne hgap

end Kasumi.Continuum.Chamber
end
#print axioms Kasumi.Continuum.Chamber.cycle_data
#print axioms Kasumi.Continuum.Chamber.cycle_solved
#print axioms Kasumi.Continuum.Chamber.obstruction
