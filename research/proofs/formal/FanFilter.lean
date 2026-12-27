import FanProjection
import FanRisk

/-! A single moving control volume for an arbitrary nonempty train. Despite dissipation uniformly greater than 32 per tile in integrated time average, the conservative projection sees exactly zero drag. -/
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
open intervalIntegral
open Buried (Gauge Train testSum measured transform)

open BuriedFV (quad Cell ConservesAverage)
open PhaseDrag (lap heat force)
open EulerRay (vel)
open PhaseAffine (dot)
variable {a : Range} {p t : ℝ} (h : Admits a p) (ht : t ∈ Icc (0:ℝ) (window a))
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

variable (T : Train a) (hn : 0 < T.points.length)

def average := Buried.powers T.points 1/T.points.length
def trainSize (t : ℝ) := T.points.length * size t
def filtered (t : ℝ) := shadow a D B z α (average T) t

theorem mean_bounds (a : Range) (l : List ℝ) (hv : ∀ p ∈ l, Admits a p) :
    a.lo * l.length ≤ Buried.powers l 1 ∧ Buried.powers l 1 ≤ a.hi * l.length := by
  induction l with
  | nil => simp [Buried.powers,testSum]
  | cons p l ih =>
    have hp := hv p (by simp)
    obtain ⟨hl,hu⟩ := ih (fun q hq => hv q (by simp [hq]))
    simp only [Buried.powers,testSum,List.map_cons,List.sum_cons,List.length_cons,
      Nat.cast_add,Nat.cast_one,pow_one] at hl hu ⊢
    constructor <;> linarith only [hp.1,hp.2,hl,hu]

theorem friction_bound (h : Admits a p) (ht : 0 < t) : 32*t < friction a p t := by
  have hh : log (span t) ≤ t := by simpa [span] using log_le_sub_one_of_pos (span_pos ht.le)
  have hp := mul_le_mul_of_nonpos_left hh (excess_neg h).le
  have he := mul_pos (mul_pos (by linarith only [strong h] : 0<p+3) (window_pos a)) ht
  unfold friction integrated
  unfold excess at *
  linarith only [he,hp]

include hn
theorem admissible_mean : Admits a (average T) := by
  have hp : 0 < (T.points.length:ℝ) := by exact_mod_cast hn
  exact ⟨(le_div_iff₀ hp).mpr (mean_bounds a _ T.valid).1,
    (div_le_iff₀ hp).mpr (mean_bounds a _ T.valid).2⟩

theorem scaled_mean : T.points.length * average T=Buried.powers T.points 1 :=
  mul_div_cancel₀ _ (by positivity)

include ht
theorem mean_probe (v : Probe) : read D B z α T t (probe v i) =
    T.points.length*cell (admissible_mean T hn) D B z α t (probe v i) := by
  let F := model D B z α v i a
  unfold read
  rw [transform T _ (fun p => F p t) (fun _ h => observe h ht D B z α v i),
    sum_affine T _ (F 1 t-F 0 t) (F 0 t) (fun _ => model_affine D B z α v i a _ t),
    observe _ ht,model_affine,←scaled_mean T hn]
  unfold F
  ring

theorem average_projection :
    ConservesAverage (trainSize T t) (read D B z α T t) (filtered D B z α T t) L hL := by
  have hq := (unique_projection (admissible_mean T hn) ht D B z α L hL
    (filtered D B z α T t)).mpr rfl
  unfold trainSize
  refine ⟨fun k => ?_,fun k u => ?_,fun k => ?_⟩
  · rw [mul_assoc,←hq.1,(base_probes L hL k).1,mean_probe ht _ _ _ _ _ T hn]
  · obtain ⟨v,hv⟩ := (base_probes L hL k).2.1 u
    rw [mul_assoc,←hq.2.1,hv,mean_probe ht _ _ _ _ _ T hn]
  rw [mul_assoc,←hq.2.2,total_probe,mean_probe ht _ _ _ _ _ T hn]

theorem unique_average (q : Cell) :
    ConservesAverage (trainSize T t) (read D B z α T t) q L hL ↔ q=filtered D B z α T t := by
  have hv : 0 < trainSize T t :=
    mul_pos (by positivity) (mul_pos (by norm_num) (span_pos ht.1))
  have he := average_projection ht D B z α L hL T hn
  exact ⟨fun hq => BuriedFV.unique_average L hL hv hq he,fun hq => hq.symm ▸ he⟩

theorem hidden_drag (q : Cell)
    (hq : ConservesAverage (trainSize T t) (read D B z α T t) q L hL) (ht' : 0<t) :
    (∀ k, heat (vel q) (autonomous q) k=0) ∧ 32*T.points.length*t < readDrag D B z α T t := by
  rw [(unique_average ht D B z α L hL T hn q).mp hq]
  refine ⟨fun _ => row_heat ..,?_⟩
  have hm := mul_lt_mul_of_pos_left (friction_bound (admissible_mean T hn) ht')
    (by positivity : 0 < (T.points.length:ℝ))
  rw [friction_affine] at hm
  rw [drag_sum _ _ _ _ _ _ ht,←scaled_mean T hn]
  linarith only [hm]

omit ht in
theorem initialized (q : Cell) :
    ConservesAverage (trainSize T 0) (read D B z α T 0) q L hL ↔
      q=row a D B z 0 (profile (startMean a α) (startGap a)) := by
  rw [unique_average ⟨le_rfl,(window_pos a).le⟩ D B z α L hL T hn q,filtered,shadow,shadow_zero,
    show z*thin 0=z by rw [density_thin le_rfl];ring]

end Kasumi.Fan
#print axioms Kasumi.Fan.mean_bounds
#print axioms Kasumi.Fan.friction_bound
#print axioms Kasumi.Fan.admissible_mean
#print axioms Kasumi.Fan.scaled_mean
#print axioms Kasumi.Fan.mean_probe
#print axioms Kasumi.Fan.average_projection
#print axioms Kasumi.Fan.unique_average
#print axioms Kasumi.Fan.hidden_drag
#print axioms Kasumi.Fan.initialized
