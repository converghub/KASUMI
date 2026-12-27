import BuriedHorner

/-! Exact recovery for any nonempty train with observed multiplicity m and pressure moments through m. Only phase zero and one snapshot are read. -/
noncomputable section
namespace Kasumi.Buried
open Set Real Finset
open SlipShock (I j s A)
open ShearLift (V frame)
open SlipLink (g)
open Amplify (planar)
open NormalTrace (State)
attribute [local simp] SlipShock.final_coord
variable {a : Range} {d x : ℝ} {n : ℕ}
variable (D : ℝ) (b : ℝ → ℝ) (y α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
  (i : I) (T : Train a) (t : ℝ) (k : Fits a d n x)

def NewtonRead (a : Range) (s t : ℝ) (m : ℕ) (raw : ℕ → ℝ) :=
  let S := decode a s raw
  4*t*(S 1-5*m+16*ratio (table (shiftPowers S) m) m)

def readHistory (s t : ℝ) (H : History a n) :=
  NewtonRead a s t H.tiles (fun j => if h : j ≤ n then H.powers s 0 ⟨j,Nat.lt_succ_of_le h⟩ else 0)

theorem identify {s : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc 0 (window a))
    (hn : 1 ≤ T.points.length) (raw : ℕ → ℝ)
    (he : ∀ j ≤ T.points.length, raw j = scan D b y α T s j) :
    readShock D b y α L hL T t = NewtonRead a s t T.points.length raw := by
  have hm (j : ℕ) (hj : j ≤ T.points.length) :
      decode a s raw j = powers T.points j := by
    rw [decode_depends (a:=a) s j (V:=scan D b y α T s)
      (fun i hi => he i (hi.trans hj)),decoded _ _ _ _ _ _ _ hs]
  rw [shock_sum _ _ _ _ _ _ _ _ ht,sum_rates _ (fun _ hp => strong (T.valid _ hp)) hm hn]
  rfl

theorem from_history {s : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc 0 (window a))
    (hn : 1 ≤ T.points.length) (hm : T.points.length ≤ n) :
    readShock D b y α L hL T t = readHistory s t (history D b y α L hL T n) := by
  apply identify _ _ _ _ _ _ _ _ hs ht hn
  intro j hj
  simp only [history,dif_pos (hj.trans hm)]
  rfl

end Kasumi.Buried
#print axioms Kasumi.Buried.identify
#print axioms Kasumi.Buried.from_history
