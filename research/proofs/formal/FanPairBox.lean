import FanSpinError

/-! In the two-observable plane the extremal prior radius and midpoint are explicit. Repeating a single tile moves both observables monotonically along a curve whose absolute-distance increment is linear in pressure. -/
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
variable {a : Range} {p t : ℝ}
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i) (i : I)

open BuriedFV (temperatureOf weight weight_pos col norm2 diss)

variable {x y δ c d : ℝ} {n : ℕ}

variable {H : List ℝ} {q r : Cell}

variable (T : Train a) (σ : Policy)

open BuriedFV (Components Within closeSum)
variable {N n : ℕ} {K ε u : ℝ} (hs : Schedule a 0 H)

variable (hu : u ∈ Icc (0:ℝ) (window a)) (ha : α ≠ 0)

open BuriedFV (copies copied_sum lower_admits upper_admits)

def homogeneous (a : Range) (N : ℕ) (u p : ℝ) : Channels :=
  (4*lag a u*(N*rate p),4*lag a u*(N*partner p))
def midPair (v w : Channels) : Channels := ((v.1+w.1)/2,(v.2+w.2)/2)
def priorPair (a : Range) (N : ℕ) (u : ℝ) :=
  midPair (homogeneous a N u a.lo) (homogeneous a N u a.hi)
def priorRange (a : Range) (N : ℕ) (u : ℝ) := 2*lag a u*N*(a.hi-a.lo)

theorem midpoint_distance (v w : Channels) :
    gap₁ (midPair v w) v=gap₁ v w/2 ∧ gap₁ (midPair v w) w=gap₁ v w/2 := by
  have he (x y : ℝ) : |(x+y)/2-x|=|x-y|/2 ∧ |(x+y)/2-y|=|x-y|/2 := by
    rw [show (x+y)/2-x=(y-x)/2 by ring,show (x+y)/2-y=(x-y)/2 by ring,
      abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_sub_comm y x]
    exact ⟨rfl,rfl⟩
  simp only [gap₁,midPair,(he _ _).1,(he _ _).2]
  constructor <;> ring

theorem pair_order {p q : ℝ} (hp : Admits a p) (hq : Admits a q) (he : p ≤ q) :
    rate p ≤ rate q ∧ partner p ≤ partner q := by
  obtain ⟨_,h₁,h₂⟩ := BuriedFV.physical_order hp hq he zero_le_one
  unfold BuriedFV.shockHeat at h₁
  unfold BuriedFV.workHeat at h₂
  unfold partner
  constructor <;> linarith only [h₁,h₂]

theorem pair_gap (N : ℕ) {p q : ℝ} (hp : Admits a p) (hq : Admits a q)
    (he : p ≤ q) (hu : 0 ≤ u) :
    gap₁ (homogeneous a N u p) (homogeneous a N u q)=4*lag a u*N*(q-p) := by
  have hl := Buried.lag_pos a hu
  obtain ⟨h₁,h₂⟩ := pair_order hp hq he
  simp only [gap₁,homogeneous]
  rw [abs_of_nonpos (sub_nonpos.mpr
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg N)) (by positivity))),
    abs_of_nonpos (sub_nonpos.mpr
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg N)) (by positivity)))]
  unfold partner
  ring

theorem aggregate_box {f : ℝ → ℝ}
    (hf : ∀ p q, Admits a p → Admits a q → p ≤ q → f p ≤ f q) :
    testSum T.points f ∈ Icc (T.points.length*f a.lo) (T.points.length*f a.hi) := by
  rcases T with ⟨xs,hv⟩
  induction xs with
  | nil => simp [testSum]
  | cons p xs ih =>
    have hp := hv p List.mem_cons_self
    have he := ih (fun y hy => hv y (List.mem_cons_of_mem p hy))
    simp only [testSum,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      Set.mem_Icc] at he ⊢
    constructor <;> linarith only [he.1,he.2,hf _ _ (lower_admits a) hp hp.1,
      hf _ _ hp (upper_admits a) hp.2]

theorem box_distance (hu : 0 ≤ u) :
    gap₁ (priorPair a T.points.length u) (expected T u) ≤ priorRange a T.points.length u := by
  have hl := Buried.lag_pos a hu
  have hh (f : ℝ → ℝ) (he : ∀ p q, Admits a p → Admits a q → p ≤ q → f p ≤ f q) :
      |(4*lag a u*(T.points.length*f a.lo)+4*lag a u*(T.points.length*f a.hi))/2-
        4*lag a u*testSum T.points f| ≤
      2*lag a u*T.points.length*(f a.hi-f a.lo) := by
    obtain ⟨h₁,h₂⟩ := aggregate_box T he
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁ hl.le,
      mul_le_mul_of_nonneg_left h₂ hl.le]
  refine (add_le_add (hh rate (fun _ _ hp hq he => (pair_order hp hq he).1))
    (hh partner (fun _ _ hp hq he => (pair_order hp hq he).2))).trans_eq ?_
  unfold partner priorRange
  ring

include hu ha in
theorem copies_read (N : ℕ) {p : ℝ} (h : Admits a p) :
    signals D B z α (BuriedFV.replicate N h) u=homogeneous a N u p := by
  rw [signals_exact hu D B z α ha,expected,homogeneous,copied_sum,copied_sum]

end Kasumi.Fan
#print axioms Kasumi.Fan.midpoint_distance
#print axioms Kasumi.Fan.pair_order
#print axioms Kasumi.Fan.pair_gap
#print axioms Kasumi.Fan.aggregate_box
#print axioms Kasumi.Fan.box_distance
#print axioms Kasumi.Fan.copies_read
