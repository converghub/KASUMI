import FiniteWidthNoisy

/-! Transfer of a certified pressure correction to the six outputs of the finite-volume shock family. The necessity statement is restricted to compensated monic readouts. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic Transfer Kasumi.BuriedFV
variable {a : Range} {J : List ℝ}
variable (D₀ : ℝ) (g₀ : ℝ → ℝ) (y₀ α : ℝ) (L : SlipShock.I → ℝ) (hL : ∀ i, 0≤L i)

theorem from_history (T₀ : Train a) (n : ℕ) (V : List ℝ) (p : ℝ[X]) :
    Lobe.combine n p (Lobe.observations (history D₀ g₀ y₀ α L hL T₀ n)) V=
    Lobe.combine n p (powers (Lobe.units T₀)) V := by
  unfold Lobe.combine Lobe.lowerSum
  exact congrArg (_-·) (Finset.sum_congr rfl fun j hj =>
    congrArg (_*·) (Lobe.normalized D₀ g₀ y₀ α L hL T₀ (Nat.le_of_lt_succ (mem_range.mp hj))))

theorem transfer_budget (ha : a.lo<a.hi) (hn : 1≤n) (hs : Schedule a J)
    (hp : Lobe.admissible n p) (hb : Budget p 1 d A) (he : 0≤A)
    (hr : oneRadius a (n+1) (n+1) 0 A J.sum≤r) :
    Lobe.solves D₀ g₀ y₀ α L hL a n J d r := by
  refine Lobe.transfer D₀ g₀ y₀ α L hL ha hn (by omega) hs he
    (fun u V => Lobe.combine n p (Lobe.observations u) V) ?_ hr
  intro T₀ V hl h
  dsimp only
  rw [from_history]
  have hu := paid hp hb h (H:=powers (Lobe.units T₀)) (E:=fun _ => 0) (by simp)
  simpa [Lobe.surcharge,Lobe.units,hl] using hu

theorem compensation (ha : a.lo<a.hi) (hn : 1≤n) (hs : Schedule a J) (hd : Eligible n d)
    (hr : oneRadius a (n+1) (n+1) 0 (amount n d) J.sum≤r) :
    Lobe.solves D₀ g₀ y₀ α L hL a n J d r :=
  transfer_budget D₀ g₀ y₀ α L hL ha hn hs (design_monic hn hd.1)
    ((designed_iff hn hd.1).mpr hd) (amount_pos hd.1 n).le hr

theorem reference_free (hn : 1≤n) (hs : Schedule a J) (ht : 0<J.sum)
    (hv : Admits a v) (hy : v<a.hi) (hd : Eligible n d)
    (h : effective n d≤Lobe.budget (n+1) (percent a v)) :
    Lobe.solves D₀ g₀ y₀ α L hL a n J d (rateGoal a (n+1) J.sum v) :=
  compensation D₀ g₀ y₀ α L hL (hv.1.trans_lt hy) hn hs hd
    ((Lobe.rule hn (effective_pos hd.1 n).le ht hv hy).mpr h)

theorem readout_target (hn : 1≤n) (hm : 0<m) (hd : Eligible n d) (x : ℝ) :
    (∃ p, Lobe.admissible n p ∧
      Noisy n m d (fun _ => 0) p (m*allowance (n+1) (n+1) x)) ↔
      effective n d≤Lobe.budget (n+1) x := by
  rw [←Lobe.divider]
  change _ ↔ amount n d≤_
  constructor
  · rintro ⟨p,hp,h⟩
    exact floor_bound hn hd.1 ⟨p,hp,(cost_iff hp hm).mp h⟩
  intro h
  have hp := design_monic hn hd.1
  exact ⟨_,hp,(cost_iff hp hm).mpr (budget_up ((designed_iff hn hd.1).mpr hd) h)⟩

theorem improvement (hn : 1≤n) (hd : d∈Ioo (0:ℝ) 1) :
    amount n d<(Lobe.lip n:ℝ)*d := by
  apply mul_lt_mul_of_pos_left _ (Lobe.lip_pos n)
  exact mul_lt_of_lt_one_right hd.1 (pow_lt_one₀ (sub_pos.mpr hd.2).le
    (sub_lt_self _ hd.1) (by omega))

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.from_history
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.transfer_budget
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.compensation
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.reference_free
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.readout_target
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.improvement
