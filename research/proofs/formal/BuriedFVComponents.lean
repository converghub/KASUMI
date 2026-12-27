import BuriedFVTrainLedger
import BuriedFVAccuracy
import BuriedNoise

/-! Reference-free reconstruction from two initial integrated observations and a rational row approximation. -/
noncomputable section
namespace Kasumi.BuriedFV
open Set Real Finset Buried
open SlipShock (I j s)
open ShearLift (V)
open SlipLink (g)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord

variable {a : Range} {p t z d : ℝ}
variable (D B α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
open Method
variable {H : List ℝ} {h : ℝ} {m : Method}

variable (b : ℝ → ℝ) (y : ℝ) (T : Train a)

structure Components where
  compression : ℝ
  shock : ℝ
  friction : ℝ
  space : ℝ
  time : ℝ
  iterate : ℝ

def closeSum (q : Components) :=
  q.compression+q.shock+q.friction+q.space+q.time+q.iterate

def exactTerms (H : List ℝ) : Components where
  compression := readWork D b y α L hL T H.sum
  shock := readShock D b y α L hL T H.sum
  friction := readDrag D b y α T H.sum
  space := trainSpace T H
  time := T.points.length*timeError a H
  iterate := T.points.length*iterError a H

def reconstruct (a : Range) (N : ℕ) (H : List ℝ) (τ w u v E : ℝ) : Components where
  compression := factor a τ H.sum * ((1-w)*v-u) - N*(16*H.sum)
  shock := factor a τ H.sum * (u+w*v)
  friction := N*(16*H.sum)
  space := N*E - factor a τ H.sum*v
  time := N*(changeU a implicitStep H-E)
  iterate := N*iterError a H

def center (n : ℕ) (a : Range) (H : List ℝ) :=
  (lowExact n a H+highExact n a H)/2
def spreadE (n : ℕ) (a : Range) (H : List ℝ) :=
  (highExact n a H-lowExact n a H)/2
def estimator (n : ℕ) (a : Range) (N : ℕ) (H : List ℝ) (τ w u v : ℝ) :=
  reconstruct a N H τ w u v (center n a H)

theorem close_noisy (a : Range) (N : ℕ) (H : List ℝ) (τ w u v E : ℝ) :
    closeSum (reconstruct a N H τ w u v E) = N*changeU a predictor H := by
  unfold closeSum reconstruct iterError
  dsimp
  ring

theorem recover_gross {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) :
    gross T t = factor a τ t*meanExcess D b y α T τ := by
  have hp : 0 < lag a τ := by unfold lag; have hw := window_pos a; positivity
  rw [meanExcess,Buried.read,transform _ _ _ (fun p h => shift_integral D b y α τ h),
    test_scale,factor,gross]
  field_simp
  ring

variable (w : Schedule a H)
include w
theorem recover_all {τ : ℝ} (hτ : 0 ≤ τ) (r : ℝ) :
    exactTerms D α L hL b y T H =
    reconstruct a T.points.length H τ r (sample D b y α T τ r)
      (meanExcess D b y α T τ) (changeExact a H.sum) := by
  have ht := allowed_time w
  have hd := drag_sum D b y α T _ ht
  have hs := recover D b y α L hL T _ ht hτ r
  have he := recover_gross D α b y T hτ H.sum
  have hw : readWork D b y α L hL T H.sum =
      factor a τ H.sum*((1-r)*meanExcess D b y α T τ-sample D b y α T τ r) -
        T.points.length*(16*H.sum) := by
    linarith only [train_budget D α L hL b y T ht,he,hd,hs]
  simp only [exactTerms,hw,hs,hd,trainSpace,he,timeError,reconstruct]

theorem exact_closure :
    closeSum (exactTerms D α L hL b y T H) = T.points.length*changeU a predictor H := by
  rw [recover_all D α L hL b y T w (le_refl (0:ℝ)) 0,close_noisy]

theorem center_bound (n : ℕ) :
    |changeExact a H.sum - center n a H| ≤ spreadE n a H := by
  obtain ⟨h1,h2⟩ := bracket n w
  unfold center spreadE
  exact abs_le.mpr ⟨by linarith only [h1],by linarith only [h2]⟩

end Kasumi.BuriedFV
#print axioms Kasumi.BuriedFV.close_noisy
#print axioms Kasumi.BuriedFV.recover_gross
#print axioms Kasumi.BuriedFV.recover_all
#print axioms Kasumi.BuriedFV.exact_closure
#print axioms Kasumi.BuriedFV.center_bound
