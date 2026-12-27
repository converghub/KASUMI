import PressureWorkReach

/-! A necessary and sufficient condition for work errors of opposite signs arbitrarily close to exact pressure and continuity. -/
noncomputable section
namespace Kasumi.PressureWork
open Finset Module Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (g : Mesh V E)
variable (u : Vec E) (p : Vec V)

def Same (f : Vec E) (r : ℝ) (y : Vec E) := balance g p y=balance g p f ∧
  sqN (R g) (defect g u p y) ≤ sqN (R g) (core g u p f)+r^2

def Nearby (r : ℝ) (y : Vec E) := balance g p y=0 ∧ sqN (R g) (defect g u p y) ≤ r^2

def Opposite (r : ℝ) := ∃ y w, Nearby g u p r y ∧ Nearby g u p r w ∧
  stored g u p y < value g u p ∧ value g u p < stored g u p w

variable {r : ℝ} (hr : 0 ≤ r) (hp : Solves g u p)

include hr in
theorem exact_range (f : Vec E) (x : ℝ) :
    (∃ y, Same g u p f r y ∧ stored g u p y - stored g u p (anchor g u p f) = x) ↔
    x=0 ∨ HasCycle g ∧ loss (speed g u) r ≤ x ∧ x ≤ gain (speed g u) r := by
  rw [←cycle_reachable g u hr]
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨z,hz,hb,rfl⟩ := (fiber g u p f y (r^2)).mp hy
    rw [free_work g u p f hz,add_sub_cancel_left] at he
    exact ⟨z,hz,hb,he⟩
  rintro ⟨z,hz,hb,he⟩
  refine ⟨_,(fiber g u p f _ (r^2)).mpr ⟨z,hz,hb,rfl⟩,?_⟩
  rw [free_work g u p f hz,add_sub_cancel_left,he]

include hp
omit [Fintype V] in
theorem ideal_balance : balance g p (corrected g u p) = 0 :=
  sub_eq_zero.mpr ((balanced ..).mp hp)

include hr in
theorem ideal_range (x : ℝ) :
    (∃ y, Nearby g u p r y ∧ stored g u p y - value g u p = x) ↔
    x=0 ∨ HasCycle g ∧ loss (speed g u) r ≤ x ∧ x ≤ gain (speed g u) r := by
  obtain ⟨ha,hb⟩ := exact_anchor g u p
  simpa only [Same,Nearby,ha,hb,perfect,ideal_balance g u p hp,sq_origin,zero_add]
    using exact_range g u p hr (corrected g u p) x

theorem reversal (hr' : 0 < r) :
    Opposite g u p r ↔ ¬∃ v, u=J g v := by
  rw [←irrotational]
  have hn := speed_nn g u
  constructor
  · rintro ⟨_,w,_,hw,_,he⟩ hc
    have hh := (ideal_range g u p hr'.le hp _).mp ⟨w,hw,rfl⟩
    have hz : gain (speed g u) r=0 := by
      simp [gain,speed,hc,len,sq_origin,min_eq_left hr'.le]
    rcases hh with h|⟨_,_,h⟩ <;> linarith
  intro hc
  have hcy : HasCycle g := ⟨_,free g u,hc⟩
  have hl := loss_neg hn hr'
  have hu := gain_pos ((speed_pos ..).mpr hc) hr'
  have h := hl.le.trans hu.le
  obtain ⟨y,hy,he⟩ := (ideal_range g u p hr'.le hp _).mpr (.inr ⟨hcy,le_rfl,h⟩)
  obtain ⟨w,hw,hf⟩ := (ideal_range g u p hr'.le hp _).mpr (.inr ⟨hcy,h,le_rfl⟩)
  exact ⟨y,w,hy,hw,by linarith only [he,hl],by linarith only [hf,hu]⟩

end Kasumi.PressureWork
#print axioms Kasumi.PressureWork.exact_range
#print axioms Kasumi.PressureWork.ideal_balance
#print axioms Kasumi.PressureWork.ideal_range
#print axioms Kasumi.PressureWork.reversal
