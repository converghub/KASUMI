import Identifiability
import Jump

/-! Strictly positive resistance laws for an entire indistinguishable
velocity history. Phase masses are prescribed, and all motions are
in the original laboratory coordinates. -/
noncomputable section
namespace Kasumi.HiddenDrag
open Finset PhaseAffine PhaseDrag Identifiability Real
variable {I A : Type*} [Fintype I] [Fintype A]
variable {v : I → A → ℝ} {m u : I → ℝ}

def standard (m : I → ℝ) (i j : I) := m i * m j
def plus (m u : I → ℝ) (i j : I) := m i*m j + u i*u j
def minus (m u : I → ℝ) (i j : I) := m i*m j - u i*u j
def Visible (v : I → A → ℝ) (m : I → ℝ) (k : I → I → ℝ) : Prop :=
  Symm k ∧ (∀ i j, 0 < k i j) ∧ force v k = force v (standard m)

omit [Fintype A] in
theorem valid {k : I → I → ℝ} (h : Visible v m k) : Law k :=
  ⟨h.1,fun i j => (h.2.1 i j).le⟩

omit [Fintype A] in
theorem regular (hm : ∀ i, 0 < m i) (v : I → A → ℝ) : Visible v m (standard m) :=
  ⟨fun _ _ => mul_comm _ _,fun i j => mul_pos (hm i) (hm j),rfl⟩

/-- Scale a nonzero contrast until every pair law stays strictly positive. -/
theorem small (hm : ∀ i, 0 < m i) (hv : ¬ Cospherical v) :
    ∃ u, balanced v u ∧ dot u (sq v) ≠ 0 ∧ ∀ i, |u i| < m i := by
  have hn := mt (sphere v).mpr hv
  rw [dual] at hn
  push_neg at hn
  obtain ⟨c,⟨hc,hc'⟩,he⟩ := hn
  let R := (∑ i, |c i| / m i) + 1
  have hp : 0 < R := add_pos_of_nonneg_of_pos
    (sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hm i).le) zero_lt_one
  have hs (x : I → ℝ) : dot (fun i => c i/R) x = dot c x / R := by
    unfold dot
    rw [div_eq_mul_inv,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    ring
  refine ⟨fun i => c i/R,⟨?_,fun a => by rw [hs,hc',zero_div]⟩,
    by rw [hs];exact div_ne_zero he hp.ne',?_⟩
  · simp only [div_eq_mul_inv,←sum_mul,hc,zero_mul]
  intro i
  have hb : |c i|/m i < R := lt_of_le_of_lt
    (single_le_sum (f:=fun j => |c j| / m j)
      (fun j _ => div_nonneg (abs_nonneg _) (hm j).le) (mem_univ i)) (lt_add_one _)
  rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp,mul_comm]
  exact (div_lt_iff₀ (hm i)).mp hb

theorem perturb (hu : ∑ i, u i = 0) (m x : I → ℝ) (i : I) :
    lap (plus m u) x i = lap (standard m) x i - u i*dot u x ∧
    lap (minus m u) x i = lap (standard m) x i + u i*dot u x := by
  have h : (∑ j, u i*u j*(x i-x j)) = -u i*dot u x := by
    calc
      _ = u i*x i*(∑ j, u j) - u i*dot u x := by
        unfold dot
        rw [mul_sum,mul_sum,←sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        ring
      _ = _ := by rw [hu];ring
  simp only [lap,plus,minus,standard,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,h]
  constructor <;> ring

omit [Fintype A] in
theorem pair (hb : balanced v u) (hs : ∀ i, |u i| < m i) :
    Visible v m (plus m u) ∧ Visible v m (minus m u) := by
  have hp (i j : I) : |u i*u j| < m i*m j := by
    rw [abs_mul]
    exact mul_lt_mul_of_nonneg_of_pos (hs i) (hs j).le (abs_nonneg _) ((abs_nonneg _).trans_lt (hs j))
  constructor
  · refine ⟨fun i j => by unfold plus; ring,fun i j => ?_,?_⟩
    · unfold plus
      linarith only [(abs_lt.mp (hp i j)).1]
    funext i a
    rw [force,(perturb hb.1 _ _ _).1,hb.2 a,mul_zero,sub_zero]
    rfl
  refine ⟨fun i j => by unfold minus; ring,fun i j => ?_,?_⟩
  · exact sub_pos.mpr (abs_lt.mp (hp i j)).2
  funext i a
  rw [force,(perturb hb.1 _ _ _).2,hb.2 a,mul_zero,add_zero]
  rfl

theorem triple (hm : ∀ i, 0 < m i) (hv : ¬ Cospherical v) :
    ∃ k l, Visible v m k ∧ Visible v m l ∧
      (∀ i, heat v k i + heat v l i = 2*heat v (standard m) i) ∧
      ∃ i, heat v k i ≠ heat v l i := by
  obtain ⟨c,hc,he,hs⟩ := small hm hv
  obtain ⟨hk,hl⟩ := pair hc hs
  have hp (i : I) : heat v (plus m c) i = heat v (standard m) i + c i*dot c (sq v)/2 ∧
      heat v (minus m c) i = heat v (standard m) i - c i*dot c (sq v)/2 := by
    rw [local_power,local_power,local_power,hk.2.2,hl.2.2,
      (perturb hc.1 _ _ _).1,(perturb hc.1 _ _ _).2]
    constructor <;> ring
  have hh : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact he (by simp [dot,h])
  obtain ⟨i,hi⟩ := hh
  refine ⟨_,_,hk,hl,fun j => by rw [(hp j).1,(hp j).2];ring,⟨i,?_⟩⟩
  rw [(hp i).1,(hp i).2]
  intro h
  exact mul_ne_zero hi he (by linarith only [h])

end Kasumi.HiddenDrag
#print axioms Kasumi.HiddenDrag.valid
#print axioms Kasumi.HiddenDrag.regular
#print axioms Kasumi.HiddenDrag.small
#print axioms Kasumi.HiddenDrag.perturb
#print axioms Kasumi.HiddenDrag.pair
#print axioms Kasumi.HiddenDrag.triple
