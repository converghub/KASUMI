import BridgeSolution

/-! Exact worst-case price of a bounded error in one signed tangential
slip reading. The complete history recorded by `data` is still available. -/
noncomputable section
namespace Kasumi.Bridge
open Continuum EulerRay SlipClock Set

def sensor (q : Q) := ((q 1).v 1 - (q 2).v 1)/2

variable {N : ℝ} (hN : 1 < N) (V : ℝ) {t ε : ℝ}

theorem sensor_eq (c t : ℝ) (x : X) :
    sensor (joined hN V c t x) = slip c t := by
  unfold joined
  split <;> simp [sensor,left,right,layer,cell,state,tangent,last3]

def floorSlip (t ε : ℝ) := max (slip 1 t) (slip 0 t - 2*ε)
def risk (t ε : ℝ) := (slip 0 t ^ 2 - floorSlip t ε ^ 2)/2
def blind (t : ℝ) := (slip 0 t ^ 2 - slip 1 t ^ 2)/2
def predict (t ε y : ℝ) :=
  1 - ((max (slip 1 t) (y-ε))^2 + (min (slip 0 t) (y+ε))^2)/2

theorem diameter {a b L H : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H)
    (hl : L ≤ a) (he : b - a ≤ 2*ε) (hp : 0 ≤ L) :
    b^2 - a^2 ≤ H^2 - (max L (H-2*ε))^2 := by
  let C := max L (H-2*ε)
  have hn : 0 ≤ C := hp.trans (le_max_left _ _)
  rcases le_total C a with h|h
  · exact sub_le_sub (pow_le_pow_left₀ (ha.trans hab) hb 2) (pow_le_pow_left₀ hn h 2)
  have hs : b-a ≤ H-C := by
    apply le_sub_comm.mpr
    exact max_le (by linarith) (by linarith)
  have hi := mul_le_mul hs (add_le_add hb h) (by linarith : 0 ≤ b+a)
    ((sub_nonneg.mpr hab).trans hs)
  change _ ≤ H^2 - C^2
  nlinarith only [hi]

theorem certificate {c y : ℝ} (hc : c ≤ 1) (ht : 0 ≤ t) (hy : |y-slip c t| ≤ ε) :
    |amount c t - predict t ε y| ≤ risk t ε := by
  have hw := bounds (slip_solution hc t) (right_mem_Icc.mpr ht)
  let a := max (slip 1 t) (y-ε)
  let b := min (slip 0 t) (y+ε)
  rw [abs_le] at hy
  have ha : a ≤ slip c t := max_le hw.1 (by linarith)
  have hb : slip c t ≤ b := le_min hw.2 (by linarith)
  have hp := (slip_pos 1 t).le
  have hu : 0 ≤ a := hp.trans (le_max_left _ _)
  have hd : b-a ≤ 2*ε := by
    have h₁ : y-ε ≤ a := le_max_right _ _
    have h₂ : b ≤ y+ε := min_le_right _ _
    linarith
  have h := diameter hu (ha.trans hb) (min_le_left _ _) (le_max_left _ _) hd hp
  change |1 - slip c t ^ 2 - (1-(a^2+b^2)/2)| ≤ _
  rw [abs_le,risk,floorSlip]
  constructor <;> linarith only [h,pow_le_pow_left₀ hu ha 2,pow_le_pow_left₀ (hu.trans ha) hb 2]

theorem attainable (ht : 0 ≤ t) (he : 0 ≤ ε) :
    ∃ c ∈ Icc (0:ℝ) 1, slip c t = floorSlip t ε := by
  have hw := (bounds (slip_solution zero_le_one t) (right_mem_Icc.mpr ht)).1
  have con : Continuous (fun c => slip c t) := by
    unfold slip
    fun_prop (disch := intros; positivity)
  exact intermediate_value_Icc' zero_le_one con.continuousOn
    ⟨le_max_left _ _,max_le hw (by linarith)⟩

abbrev History (A : ℝ) := (X → Q) × (Icc 0 (duration A) → X → Reading)

def Safe (t : ℝ) (x : X) (ε : ℝ) (F : History (scale hN) → ℝ → ℝ) (r : ℝ) :=
  ∀ c ∈ Icc (0:ℝ) 1, ∀ y, |y - sensor (joined hN V c t x)| ≤ ε →
    |cumulative (scale hN) (joined hN V c) t x -
      F (data (scale hN) (joined hN V c)) y| ≤ r

theorem sharp (ht : t ∈ Icc 0 (duration (scale hN))) (he : 0 ≤ ε) (x : X) (r : ℝ) :
    (∃ F, Safe hN V t x ε F r) ↔ risk t ε ≤ r := by
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨c,hc,h⟩ := attainable ht.1 he
    let y := slip 0 t - ε
    have hy : |y - sensor (joined hN V 0 t x)| ≤ ε := by
      rw [sensor_eq,abs_le]
      unfold y
      constructor <;> linarith
    have hz : |y - sensor (joined hN V c t x)| ≤ ε := by
      rw [sensor_eq,abs_le]
      unfold y
      exact ⟨by linarith [(bounds (slip_solution hc.2 t) (right_mem_Icc.mpr ht.1)).2],
        by linarith [show slip 0 t - 2*ε ≤ floorSlip t ε from le_max_right _ _]⟩
    have a := hF 0 ⟨le_rfl,zero_le_one⟩ y hy
    have b := hF c hc y hz
    rw [measured hN V zero_le_one ht,same_data hN V zero_le_one hc.2,abs_le,amount] at a
    rw [measured hN V hc.2 ht,abs_le,amount,h] at b
    unfold risk
    linarith only [a.1,b.2]
  intro hr
  refine ⟨fun _ => predict t ε,?_⟩
  intro c hc y hy
  rw [sensor_eq] at hy
  rw [measured hN V hc.2 ht]
  exact (certificate hc.2 ht.1 hy).trans hr

def Unassisted (t : ℝ) (x : X) (F : History (scale hN) → ℝ) (r : ℝ) :=
  ∀ c ∈ Icc (0:ℝ) 1, |cumulative (scale hN) (joined hN V c) t x -
    F (data (scale hN) (joined hN V c))| ≤ r

theorem unassisted (ht : t ∈ Icc 0 (duration (scale hN))) (x : X) (r : ℝ) :
    (∃ F, Unassisted hN V t x F r) ↔ blind t ≤ r := by
  have he : 0 ≤ slip 0 t := (slip_pos _ _).le
  have ee : risk t (slip 0 t) = blind t := by
    unfold risk floorSlip blind
    rw [max_eq_left (by linarith [(slip_pos 1 t)])]
  constructor
  · rintro ⟨F,hF⟩
    rw [← ee,← sharp hN V ht he x]
    exact ⟨fun h _ => F h,fun c hc _ _ => hF c hc⟩
  intro hr
  refine ⟨fun _ => predict t (slip 0 t) 0,?_⟩
  intro c hc
  rw [measured hN V hc.2 ht]
  have hy : |0 - slip c t| ≤ slip 0 t := by
    rw [zero_sub,abs_neg,abs_of_pos (slip_pos _ _)]
    exact (bounds (slip_solution hc.2 t) (right_mem_Icc.mpr ht.1)).2
  exact (certificate hc.2 ht.1 hy).trans (ee.le.trans hr)

theorem exact_reading (ht : 0 ≤ t) : risk t 0 = 0 := by
  have hw := (bounds (slip_solution zero_le_one t) (right_mem_Icc.mpr ht)).1
  simp [risk,floorSlip,max_eq_right hw]

theorem instrument {c : ℝ} (hc : c ≤ 1) (ht : t ∈ Icc 0 (duration (scale hN))) (x : X) :
    cumulative (scale hN) (joined hN V c) t x =
      1 - sensor (joined hN V c t x)^2 := by
  rw [measured hN V hc ht,sensor_eq,amount]

end Kasumi.Bridge
#print axioms Kasumi.Bridge.sensor_eq
#print axioms Kasumi.Bridge.diameter
#print axioms Kasumi.Bridge.certificate
#print axioms Kasumi.Bridge.attainable
#print axioms Kasumi.Bridge.sharp
#print axioms Kasumi.Bridge.unassisted
#print axioms Kasumi.Bridge.exact_reading
#print axioms Kasumi.Bridge.instrument
