import CompactOracle

/-! A certified executable binary search for the compact coordinate. All comparisons in its loop are rational number comparisons. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.Transfer.Compact
open Polynomial Finset Set Filter Stationary Extremal
open scoped Polynomial Topology

variable {a : Range} {N n i j m k : ℕ} {x y z B s c t q r u v : ℝ} {f g : ℕ → ℝ}
variable {P : Fin m → Channel ℚ} {b l w d e : ℚ} {q₀ : ℝ}
variable {C : Fin m → Channel ℝ}
open PressureScan
variable {full : ℚ} {box : ℚ × ℚ}
variable (hn : 2≤N) (hb : (b:ℝ)=base a) (hd : (d:ℝ)=depthOf a)
    (h : Valid (liftAll P))

def steps (N : ℕ) (b d : ℚ) (P : Fin m → Channel ℚ) (k : ℕ) :=
  let charges := scans N P
  find (accept N b P charges) (shrink N b d) k

def level {R : Type} [_root_.Field R] (N : ℕ) (B t u : R) :=
  32*t*heatGap N B (expand N B u)

def band (N : ℕ) (b d t : ℚ) (P : Fin m → Channel ℚ) (k : ℕ) :=
  let box := steps N b d P k
  (level N b t box.1,level N b t box.2)

theorem cast_level (N : ℕ) (b d w : ℚ) :
    (level (R:=ℚ) N b w d:ℝ)=level N (b:ℝ) (w:ℝ) (d:ℝ) := by
  simp [level,rational_gap,cast_expand]

include hn hb hd h
theorem accepts : Oracle (shrink N b d) (limitZ a N (liftAll P))
    (accept N b P (scans N P)) := by
  intro u hu hu'
  have he : (u:ℝ)∈Set.Icc (0:ℝ) (shrink N (base a) (depthOf a)) := by
    rw [←hb,←hd,←cast_shrink]
    exact ⟨by exact_mod_cast hu,by exact_mod_cast hu'⟩
  rw [←inside hn h he,accept,decide_eq_true_eq,scans,cache_eq]
  refine forall_congr' (fun i => ?_)
  rw [←Rat.cast_le (K:=ℝ),planned,cast_expand,hb,Rat.cast_mul,Rat.cast_ofNat]
  rfl

theorem positions (k : ℕ) :
    Fits (shrink N b d) (limitZ a N (liftAll P)) k (steps N b d P k) := by
  apply fits _ (accepts hn hb hd h)
  rw [cast_shrink,hb,hd]
  exact limit_bounds hn h a

end Kasumi.Buried.Moment.Higher.Transfer.Compact
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.cast_level
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.accepts
#print axioms Kasumi.Buried.Moment.Higher.Transfer.Compact.positions
