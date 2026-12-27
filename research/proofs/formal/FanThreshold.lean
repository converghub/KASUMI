import FanHistory

/-! The total internal energy, every measured conservative quantity and even the true friction history can agree while shock heat and compression differ in opposite directions. The sharp pressure degree is the number of tiles. -/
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
open Buried (Matches)
variable {a : Range} {t : ℝ} {S T : Train a} {n N : ℕ}
variable (D B z α : ℝ) (L : I → ℝ) (hL : ∀ i, 0 ≤ L i)
variable (t : ℝ) (ha : a.lo < a.hi) (ht : t ∈ Icc (0:ℝ) (window a))

open Buried (ringTrain ring_count splitRate)
def reconstruct (z t : ℝ) (u : Instant a) (H : History a n) :=
  Buried.NewtonRead a u t H.count (fun j =>
    if h : j ≤ n then H.powers z u 0 ⟨j,Nat.lt_succ_of_le h⟩ else 0)

include ht
theorem from_snapshot (u : Instant a) (hT : 1 ≤ T.points.length) (hc : T.points.length ≤ n) :
    readShock D B z α L hL T t= reconstruct z t u (history D B α T n) := by
  rw [shock_link _ _ _ _ _ _ _ _ ht]
  apply Buried.identify _ _ _ _ _ _ _ _ u.property.1 ht hT
  intro j hj
  simp only [history,dif_pos (hj.trans hc)]
  exact scan_same D B z α T j u.property.1

theorem ring_loss (hn : 2 ≤ N) :
    readShock D B z α L hL (ringTrain a N 0) t -
      readShock D B z α L hL (ringTrain a N π) t=64*t*splitRate a N := by
  rw [shock_link _ _ _ _ _ _ _ _ ht,shock_link _ _ _ _ _ _ _ _ ht,
    Buried.shock_sum _ _ _ _ _ _ _ _ ht,Buried.shock_sum _ _ _ _ _ _ _ _ ht,
    ←mul_sub,Buried.ring_rate (by omega : 1<N)]
  ring

theorem tradeoff (hn : 1 ≤ n) (hu : n < N) :
    let U := ringTrain a N 0
    let V := ringTrain a N π
    let Δ := 64*t*splitRate a N
    history D B α U n=history D B α V n ∧
    gain D B z α L hL U t=gain D B z α L hL V t ∧
    readDrag D B z α U t=readDrag D B z α V t ∧
    readShock D B z α L hL U t-readShock D B z α L hL V t=Δ ∧
    readWork D B z α L hL V t-readWork D B z α L hL U t=Δ := by
  have he := Buried.ring_matches (a:=a) hu 0 π
  have hm := equal_gains D B z α L hL he hn ht.1
  have hw := equal_drag D B z α he hn ht
  have hg := ring_loss (a:=a) D B z α L hL t ht (show 2 ≤ N by omega)
  refine ⟨equal_history D B α he hn,hm,hw,hg,?_⟩
  rw [train_budget _ _ _ _ _ _ _ _ ht,train_budget _ _ _ _ _ _ _ _ ht] at hm
  linarith only [hg,hm,hw]

include ha in
theorem necessary_sufficient (hn : 1 ≤ n) (hi : 0 < t) (hN : 0 < N) :
    (∃ rule : History a n → ℝ, ∀ T : Train a, T.points.length=N →
      rule (history D B α T n)=readShock D B z α L hL T t) ↔ N ≤ n := by
  constructor
  · rintro ⟨rule,h⟩
    by_contra! hh
    obtain ⟨he,_,_,hg,_⟩ := tradeoff D B z α L hL t ht hn hh
    rw [←h _ (ring_count a N 0),←h _ (ring_count a N π),he,sub_self] at hg
    have hp := Buried.split_positive a N hN ha
    exact (show 0 < 64*t*splitRate a N by positivity).ne hg
  intro h
  let u : Instant a := ⟨0,le_rfl,(window_pos a).le⟩
  exact ⟨reconstruct z t u,fun _ hT =>
    (from_snapshot D B z α L hL t ht u (by omega) (hT.le.trans h)).symm⟩

end Kasumi.Fan
#print axioms Kasumi.Fan.from_snapshot
#print axioms Kasumi.Fan.ring_loss
#print axioms Kasumi.Fan.tradeoff
#print axioms Kasumi.Fan.necessary_sufficient
