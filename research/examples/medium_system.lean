import medium_port_lip
import medium_cap
import medium_metric

noncomputable section
namespace Kasumi.FreeBoundary.Medium
open Coupled hiding elastic
open Material MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Four labelled losses, shock heating, recoverable compression and supplied work. -/
abbrev Book := (Fin 4 → ℝ) × ℝ × ℝ × ℝ
abbrev State (H : Type) := H × H × Book

structure System (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  L : Kernel H
  b : Body
  inlet : Port H
  ports : Fin 4 → Port H
  gain : ℝ
  gain_nonneg : 0 ≤ gain
  inertia : Inertia L b := baseline L b

def heat (z : Book) := (∑ i, z.1 i) + z.2.1
def start (q v : H) : State H := (q,v,0)
def valid (S : System H) : Set (State H) := {y | y.1 ∈ Good S.L S.b.region}

theorem open_valid (S : System H) : IsOpen (valid S) :=
  (open_good S.L S.b.compact).preimage continuous_fst

theorem near_four {E : Type} [NormedAddCommGroup E] {x : E} {f : Fin 4 → E → ℝ}
    (h : ∀ i, NearLip (f i) x) : NearLip (fun y i => f i y) x := by
  have e : (fun y i => f i y) = (fun y => ∑ i, (f i y) • (Pi.single i (1:ℝ) : Fin 4 → ℝ)) := by
    funext y j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [e]
  exact NearLip.sum _ (f:=fun i y => (f i y) • (Pi.single i (1:ℝ) : Fin 4 → ℝ))
    (fun i _ => (h i).smul (.const _))

theorem heat_lip (z : Book) : NearLip heat z :=
  (NearLip.sum Finset.univ (f:=fun (i : Fin 4) (p : Book) => p.1 i) (x:=z) (fun i _ => smooth_lip
    (((contDiff_apply ℝ ℝ i).comp contDiff_fst).contDiffAt))).add
    (smooth_lip (f:=fun p : Book => p.2.1) (contDiff_fst.comp contDiff_snd).contDiffAt)

theorem first_rate {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : ℝ → E × F} {t : ℝ} {v : E × F}
    (h : HasDerivAt x v t) : HasDerivAt (fun s => (x s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t h

theorem second_rate {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : ℝ → E × F} {t : ℝ} {v : E × F}
    (h : HasDerivAt x v t) : HasDerivAt (fun s => (x s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t h

theorem heat_rate {z : ℝ → Book} {d : Book} {t : ℝ} (h : HasDerivAt z d t) :
    HasDerivAt (fun s => heat (z s)) (heat d) t :=
  (HasDerivAt.sum (A:=fun i s => (z s).1 i) (A':=d.1) (u:=Finset.univ)
    (fun i _ => hasDerivAt_pi.mp (first_rate h) i)).add (first_rate (second_rate h))

variable (S : System H)

def factor (z : Book) := 1 + S.gain * max (heat z) 0
def changes (v : H) (z : Book) : Book :=
  (fun i => factor S z * (S.ports i).loss v, S.inlet.shock v, S.inlet.rev v, S.inlet.input v)
def applied (v : H) (z : Book) :=
  S.inlet.load v - factor S z • ∑ i, (S.ports i).drag v

theorem factor_positive (z : Book) : 0 < factor S z :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg S.gain_nonneg (le_max_right _ _))

theorem factor_lip (z : Book) : NearLip (factor S) z :=
  (NearLip.const 1).add ((NearLip.const _).mul (heat_lip z).posPart)

theorem changes_lip (y : State H) : NearLip (fun p : State H => changes S p.2.1 p.2.2) y := by
  have hv : NearLip (fun p : State H => p.2.1) y :=
    smooth_lip (contDiff_fst.comp contDiff_snd).contDiffAt
  have hz : NearLip (fun p : State H => p.2.2) y :=
    smooth_lip (contDiff_snd.comp contDiff_snd).contDiffAt
  exact (near_four (f:=fun i (p : State H) => factor S p.2.2 * (S.ports i).loss p.2.1)
    (fun i => ((factor_lip S _).comp hz).mul (((S.ports i).loss_lip _).comp hv))).pair
    (((S.inlet.shock_lip _).comp hv).pair (((S.inlet.rev_lip _).comp hv).pair
      ((S.inlet.input_lip _).comp hv)))

variable [CompleteSpace H]

theorem applied_lip (y : State H) : NearLip (fun p : State H => applied S p.2.1 p.2.2) y := by
  have hv : NearLip (fun p : State H => p.2.1) y :=
    smooth_lip (contDiff_fst.comp contDiff_snd).contDiffAt
  have hz : NearLip (fun p : State H => p.2.2) y :=
    smooth_lip (contDiff_snd.comp contDiff_snd).contDiffAt
  exact ((S.inlet.load_lip _).comp hv).sub (((factor_lip S _).comp hz).smul
    (NearLip.sum _ (f:=fun i (p : State H) => (S.ports i).drag p.2.1)
      (fun i _ => ((S.ports i).drag_lip _).comp hv)))

theorem applied_power (v : H) (z : Book) :
    ⟪applied S v z,v⟫ + heat (changes S v z) + S.inlet.rev v = S.inlet.input v := by
  simp only [applied,heat,changes,inner_sub_left,real_inner_smul_left,sum_inner,
    Port.drag_work,← Finset.mul_sum]
  linarith [S.inlet.load_work v]

end Kasumi.FreeBoundary.Medium
end
#print axioms Kasumi.FreeBoundary.Medium.open_valid
#print axioms Kasumi.FreeBoundary.Medium.near_four
#print axioms Kasumi.FreeBoundary.Medium.heat_lip
#print axioms Kasumi.FreeBoundary.Medium.first_rate
#print axioms Kasumi.FreeBoundary.Medium.second_rate
#print axioms Kasumi.FreeBoundary.Medium.heat_rate
#print axioms Kasumi.FreeBoundary.Medium.factor_positive
#print axioms Kasumi.FreeBoundary.Medium.factor_lip
#print axioms Kasumi.FreeBoundary.Medium.changes_lip
#print axioms Kasumi.FreeBoundary.Medium.applied_lip
#print axioms Kasumi.FreeBoundary.Medium.applied_power
