import DeepFloorPulse

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band
abbrev Place := Label 128 80
abbrev Train := ℕ → ℝ
def startAt (i : ℕ) := i*16
def reach (i x : ℕ) := ramp 80 (startAt i) x
def active (i x : ℕ) := startAt i ≤ x ∧ x < startAt i + 80
instance (i x : ℕ) : Decidable (active i x) := by unfold active; infer_instance


namespace Train
variable (X : Train) (f : Fin 80 → ℝ)

def edge (x : ℕ) := ∑ i ∈ range 28, X i*reach i x

def change (x : ℕ) := ∑ i ∈ range 28, if active i x then X i else 0

def area2 (i x : ℕ) := reach i x * (reach i x+1) + 160*(x-startAt i-80)

def path (x : ℕ) := ∑ i ∈ range 28, X i*area2 i x/2

def offset (x : ℕ) := ∑ i ∈ range 28, X i * fringe f (startAt i) x

def current (x : ℕ) := X.edge x*f x - X.offset f x

def expense (G : Guide) (R : ℝ) (n x : ℕ) :=
  ∑ i ∈ range 28, if active i x then |X i| * G.budget R 80 (reach i x) n else 0

theorem step (x : ℕ) : X.edge (x+1)-X.edge x = X.change x := by
  rw [edge,edge,change,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold reach active
  rw [climb]
  split <;> ring

theorem path_step (x : ℕ) : X.path (x+1)-X.path x = X.edge (x+1) := by
  have he (i : ℕ) : area2 i (x+1)=area2 i x+2*reach i (x+1) := by
    unfold area2
    by_cases h : active i x
    · unfold active at h
      rw [show reach i (x+1) = reach i x+1 by unfold reach ramp; omega,
        show x+1-startAt i-80=0 by omega,show x-startAt i-80=0 by omega]
      ring
    rw [show reach i (x+1) = reach i x by unfold active at h; unfold reach ramp; omega]
    rcases lt_or_ge x (startAt i) with hz|hz
    · simp [show reach i x=0 by unfold reach ramp; omega,
        show x+1-startAt i-80=0 by omega,show x-startAt i-80=0 by omega]
    unfold active at h
    rw [show reach i x=80 by unfold reach ramp; omega]
    omega
  unfold path edge
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [he]
  push_cast
  ring

theorem current_step (x : ℕ) : X.current f (x+1) - X.current f x =
    X.edge (x+1)*(f ((x:Fin 80)+1)-f x) := by
  have he : X.offset f (x+1)-X.offset f x = X.change x*f x := by
    rw [offset,offset,change,← sum_sub_distrib,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sub,fringe_step]
    unfold active
    split <;> ring
  rw [← X.step] at he
  unfold current
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [he]

theorem at_zero : X.edge 0 = 0 ∧ X.path 0 = 0 ∧ X.current f 0 = 0 := by
  simp [current,offset,path,edge,fringe,area2,reach,ramp,prior]

theorem offset_le (G : Guide) (R : ℝ) (n : ℕ) (hf : ∑ j, f j = 0)
    (hb : ∀ i ∈ range 28, ∀ r ≤ 80,
      |prior (shifted f (startAt i)) r| ≤ G.budget R 80 r n) (x : ℕ) :
    |X.offset f x| ≤ X.expense G R n x := by
  unfold offset expense
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul]
  split
  · exact mul_le_mul_of_nonneg_left
      (hb i hi (reach i x) (by unfold reach ramp; exact min_le_left _ _)) (abs_nonneg _)
  next h =>
    unfold active at h
    rcases le_total x (startAt i) with hs|hs
    · simp [fringe,ramp,Nat.sub_eq_zero_of_le hs,prior]
    rw [fringe,show ramp 80 (startAt i) x=80 by unfold ramp; omega,
        prior_full,shift_sum,hf]
    simp
end Train

end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.Train.current_step
#print axioms Kasumi.Grid.Deep.Tide.Train.path_step
#print axioms Kasumi.Grid.Deep.Tide.Train.offset_le
