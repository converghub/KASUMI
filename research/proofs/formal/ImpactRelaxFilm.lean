import ImpactRelaxTrial
import ImpactHeats

/-! The transverse component of the actual liquid equations per unit
mass, followed by its normalization to the total drag of both strips.
The cell stores the released energy. The film exports this part through
its thermal flux, so their complete storage histories are distinct. -/
noncomputable section
namespace Kasumi.Impact.Relax
open Coupled CompareFV FaceHeat

theorem restart (d : Film.Setup) (a s : ℝ) :
    decay (Film.drift d a) a s = Film.drift d s := by
  rw [decay,Film.drift,Film.drift,mul_assoc,←Real.exp_add]
  congr 2
  ring

theorem comoving (d : Film.Setup) (a : ℝ) (f : Fluid) (v : ℝ) (b i : Bool) (z : X) :
    let q := curve (Film.drift d a) a (z 0)
    (Film.wet d f v b i).v z 2 - (d.α * Film.y b z + Film.sign b * d.V) = q.u () i () ∧
    f.ρ * (momentumRate q flux () i () + closed.p () i ()) =
      -Coupled.resistance (Film.bath d f v b) z i 2 ∧
    f.ρ * PhaseDrag.heat (q.u ()) (flux.k ()) i =
      PhaseDrag.heat (velocities (Film.bath d f v b) z) ((Film.bath d f v b).resistance z) i := by
  intro q
  unfold q curve
  rw [restart,acceleration,heating,Film.wet_force,Film.wet_drag,if_pos rfl]
  refine ⟨?_,?_,rfl⟩
  · change Film.lateral d b i z - _ = Film.sign i * Film.drift d (z 0)
    rw [Film.lateral,add_sub_cancel_left]
  change f.ρ * -(Film.sign i * Film.drift d (z 0)) = _
  ring

def normalizer (S : Stack) := Real.sqrt (2 * Film.waterMass S)

variable (d : Film.Setup) {S : Stack} (p : Window S)

def initial := normalizer S * Film.drift d p.start
def step (N : ℕ) := Film.elapsed p / N
def ticks (N : ℕ) := grid p.start (step p N)

theorem initial_pos : 0 < initial d p :=
  mul_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) (Film.water_mass_pos S))) (Film.drift_pos d _)

theorem normalized (s : ℝ) :
    decay (initial d p) p.start s = normalizer S * Film.drift d s := by
  rw [initial,decay,mul_assoc,←restart d p.start s]
  rfl

theorem scaled_kinetic (s : ℝ) :
    (decay (initial d p) p.start s)^2 = 2*Film.waterMass S*(Film.drift d s)^2 := by
  rw [normalized,mul_pow,normalizer,Real.sq_sqrt (mul_nonneg (by norm_num) (Film.water_mass_pos S).le)]

theorem scaled_power (s : ℝ) :
    power scheme s (curve (initial d p) p.start s) = 4*Film.waterMass S*(Film.drift d s)^2 := by
  rw [curve,input,scaled_kinetic]
  ring

theorem matched :
    semivalue scheme (curve (initial d p) p.start) p.start p.finish = Film.dragTotal d p := by
  have he := scaled_kinetic d p p.start
  rw [initial_decay] at he
  rw [semidiscrete (initial_pos d p) (Film.ordered_time p).le,he,scaled_kinetic,Film.dragTotal]
  ring

variable {N : ℕ}

theorem step_pos (hn : 0 < N) : 0 < step p N :=
  div_pos (Film.elapsed_pos p) (Nat.cast_pos.mpr hn)

theorem finish_grid (hn : 0 < N) : ticks p N N = p.finish := by
  rw [ticks,grid,step,mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne',Film.elapsed]
  ring

theorem film_trial (hn : 0 < N) {z : ℕ → ℝ} (hz : Admissible (initial d p) z N) :
    let u := initial d p
    Trial gas scheme (curve u p.start) (ticks p N) (track u (be u (step p N)))
      (track u z) N p.start p.finish := by
  have h := trial p.start (initial_pos d p) (step_pos p hn) hz
  rw [show grid p.start (step p N) N = p.finish from finish_grid p hn] at h
  exact h

end Kasumi.Impact.Relax
#print axioms Kasumi.Impact.Relax.restart
#print axioms Kasumi.Impact.Relax.comoving
#print axioms Kasumi.Impact.Relax.initial_pos
#print axioms Kasumi.Impact.Relax.normalized
#print axioms Kasumi.Impact.Relax.scaled_kinetic
#print axioms Kasumi.Impact.Relax.scaled_power
#print axioms Kasumi.Impact.Relax.matched
#print axioms Kasumi.Impact.Relax.step_pos
#print axioms Kasumi.Impact.Relax.finish_grid
#print axioms Kasumi.Impact.Relax.film_trial
