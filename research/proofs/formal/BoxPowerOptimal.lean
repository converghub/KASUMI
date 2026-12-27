import BoxPowerZero

/-! Best possible multiplicative constants for every positive total clock at each order. The upper extremum is a single step and equal partitions approach the lower one. -/
noncomputable section
namespace Kasumi.PressureBox
open Set

open BuriedFV
variable {X : List ℝ} {x : ℝ}

variable {s a b : ℝ} (n : ℕ)

def fine (n : ℕ) (s : ℝ) := if n=0 then (Real.exp (-s)-decay s)/s else decay s

def costBands (n : ℕ) (s a b : ℝ) :=
  ∀ X, BuriedFV.Small X → X.sum=s → a*P X (n+1)≤gap n X ∧ gap n X≤b*P X (n+1)

theorem both_bounds (w : BuriedFV.Small X) (hs : 0<X.sum) :
    fine n X.sum*P X (n+1)≤gap n X ∧ gap n X≤1/(1+X.sum)*P X (n+1) := by
  constructor
  · by_cases hn : n=0
    · subst n
      simp only [fine,if_true,zero_add,Pone,div_mul_cancel₀ _ hs.ne']
      exact (zero_width w).1
    rw [fine,if_neg hn]
    exact (width_sharp w n).1
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm]
  exact (width_sharp w n).2

theorem approach (w : BuriedFV.Small X) (hs : 0<X.sum)
    (hu : 0≤x) (hl : x≤1/2) (hh : ∀ z∈X, z≤x) :
    gap n X ≤ (fine n X.sum+4*x)*P X (n+1) := by
  by_cases hn : n=0
  · subst n
    simp only [fine,if_true,zero_add,Pone,add_mul,div_mul_cancel₀ _ hs.ne']
    linarith only [zero_rate w hu (by linarith only [hl]) hh,mul_nonneg hu hs.le]
  rw [fine,if_neg hn]
  exact mesh_rate n w (by omega) hu hl hh

theorem divided (hs : 0<s) (hl : s≤1/14) (hx : 0<x) :
    ∃ X, BuriedFV.Small X ∧ X.sum=s ∧ ∀ z∈X, z≤x := by
  obtain ⟨k,hk⟩ := exists_nat_gt (s/x)
  have hp := (div_pos hs hx).trans hk
  have hb : s/k≤x := (div_le_iff₀ hp).mpr
    (((div_lt_iff₀ hx).mp hk).le.trans_eq (mul_comm _ _))
  refine ⟨List.replicate k (s/k),?_⟩
  have hh : (List.replicate k (s/k)).sum=s := by
    rw [List.sum_replicate,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']
  exact ⟨⟨fun z hz => (List.mem_replicate.mp hz).2.symm ▸ (div_pos hs hp).le,hh.le.trans hl⟩,hh,
    fun z hz => (List.mem_replicate.mp hz).2.trans_le hb⟩

theorem best_factors (hs : 0<s) (hl : s≤1/14) :
    costBands n s a b ↔ a≤fine n s ∧ 1/(1+s)≤b := by
  constructor
  · intro h
    constructor
    · apply le_of_not_gt
      intro hc
      let x := min (1/2) ((a-fine n s)/8)
      have hx : 0<x := lt_min (by norm_num) (by have := sub_pos.mpr hc; positivity)
      obtain ⟨X,w,he,hh⟩ := divided hs hl hx
      have ht := hs.trans_eq he.symm
      have hu := (h X w he).1.trans (approach n w ht hx.le (min_le_left _ _) hh)
      rw [he] at hu
      have hq := le_of_mul_le_mul_right hu (Ppos w (n+1) ht)
      have hr : x≤(a-fine n s)/8 := min_le_right _ _
      linarith only [hr,hq,hc]
    have w : BuriedFV.Small [s] := ⟨by simpa using hs.le,by simpa using hl⟩
    have he : [s].sum=s := by simp
    have hh := (h [s] w he).2
    have hu := mul_le_mul_of_nonneg_left hh (show 0≤1+s by positivity)
    rw [sole n s hs.le,mul_comm b,←mul_assoc,mul_comm (1+s),mul_assoc] at hu
    rw [div_le_iff₀ (by positivity),mul_comm b]
    have hp := Ppos w (n+1) (hs.trans_eq he.symm)
    exact le_of_mul_le_mul_left (by rw [mul_one]; exact hu) hp
  rintro ⟨ha,hb⟩ X w h
  subst s
  obtain ⟨he,hf⟩ := both_bounds n w hs
  exact ⟨(mul_le_mul_of_nonneg_right ha (Pnonneg w _)).trans he,
    hf.trans (mul_le_mul_of_nonneg_right hb (Pnonneg w _))⟩

end Kasumi.PressureBox
#print axioms Kasumi.PressureBox.both_bounds
#print axioms Kasumi.PressureBox.approach
#print axioms Kasumi.PressureBox.divided
#print axioms Kasumi.PressureBox.best_factors
