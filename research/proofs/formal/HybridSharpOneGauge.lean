import HybridSharpNear

/-! One nondegenerate gauge at its full sum interval: the joint pressure radius equals the load radius, with a rational attaining report. -/
noncomputable section
namespace Kasumi.HybridSharp
open BuriedFV PressureBox InstrumentReview

def readings (l v : ℚ) : List (Span ℚ) := [⟨l,v⟩]

variable {l v : ℚ}

theorem readings_valid (hl : 1<l) (hv : l≤v) : ready (readings l v) l v=true := by
  simp [ready,readings,base,PressureBox.top,hl,hv]

theorem gauge_issuable (hl : 1<l) (hv : l≤v) : Issuable (gauge l v) (readings l v) l v := by
  apply (permit _ _ _ _).mp
  simp only [permitted,gauge_valid hl hv,readings_valid hl hv,Bool.and_self,Bool.true_and,
    decide_eq_true_eq]
  exact ⟨rfl,by simp [readings,gauge]⟩

theorem midpoint_errors {a b x : ℝ} (ha : 1<a) (hx : a≤x) (hy : x≤b) :
    let z := (a+b)/2
    |x-z| ≤ (b-a)/2 ∧ |PressureBox.heat x-PressureBox.heat z| ≤ (b-a)/2 ∧
      |(x-PressureBox.heat x)-(z-PressureBox.heat z)| ≤ (b-a)/2 := by
  dsimp only
  have hz : 1<(a+b)/2 := by linarith only [ha,hx,hy]
  rcases le_total x ((a+b)/2) with h|h
  · obtain ⟨h₁,h₂⟩ := gentle_heat x (ha.trans_le hx) _ h
    simp only [abs_le]
    constructor
    · constructor <;> linarith only [hx,hy]
    constructor <;> constructor <;> linarith only [hx,hy,h₁,h₂]
  obtain ⟨h₁,h₂⟩ := gentle_heat _ hz x h
  simp only [abs_le]
  constructor
  · constructor <;> linarith only [hx,hy]
  constructor <;> constructor <;> linarith only [hx,hy,h₁,h₂]

theorem one_total (X : List ℝ) (hc : X.length=1) :
    total PressureBox.heat X=PressureBox.heat X.sum := by
  rcases X with _|⟨x,X⟩
  · simp at hc
  have he : X=[] := by simpa using hc
  rw [he]
  simp [PressureBox.total]

theorem one_radius (hl : 1<l) (hv : l≤v) :
    (PressureBox.run (readings l v) l v).radius=(v-l)/2 := by
  have w := (prepared _ _ _).mp (readings_valid hl hv)
  let D := Domain (boxes (readings l v)) (l:ℝ) (v:ℝ)
  let z := ((l:ℝ)+v)/2
  let r := ((v:ℝ)-l)/2
  have bound (X : List ℝ) (hx : X∈D) :
      |X.sum-z|≤r ∧ |total PressureBox.heat X-PressureBox.heat z|≤r ∧
      |1*X.sum-total PressureBox.heat X-(z-PressureBox.heat z)|≤r := by
    have hlen : X.length=1 := by
      rw [←count hx.1]
      simp [boxes,readings]
    rw [one_mul,one_total X hlen]
    exact midpoint_errors (by exact_mod_cast hl) hx.2.1 hx.2.2
  have upper : worst (boxes (readings l v)) (l:ℝ) (v:ℝ)≤r :=
    (optimum w).mp ⟨z,PressureBox.heat z, fun X hx => (bound X hx).1,
      fun X hx => (bound X hx).2.1,fun X hx => (bound X hx).2.2⟩
  have lower : r ≤ worst (boxes (readings l v)) (l:ℝ) (v:ℝ) :=
    le_trans (le_max_left _ _) (price_one w).1
  have e := le_antisymm upper lower
  suffices ((PressureBox.run (readings l v) l v).radius:ℝ)=((v:ℝ)-l)/2 by exact_mod_cast this
  rw [(run_eq _ _ _).2.1,e]

end Kasumi.HybridSharp
#print axioms Kasumi.HybridSharp.readings_valid
#print axioms Kasumi.HybridSharp.gauge_issuable
#print axioms Kasumi.HybridSharp.midpoint_errors
#print axioms Kasumi.HybridSharp.one_total
#print axioms Kasumi.HybridSharp.one_radius
