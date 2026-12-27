import FiniteWidthSharp

/-! Worst-case compensated measurements and separately audited errors in the lower sums. The box model here imposes no mutual consistency between the noisy lower sums and raw records. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {U V : List ℝ} {H E : ℕ → ℝ}

/-- A statement about all arrays of the specified length, with independent errors
in the recorded lower sums. -/
def Noisy (n m : ℕ) (d : ℝ) (E : ℕ → ℝ) (p : ℝ[X]) (A : ℝ) :=
  ∀ (U V : List ℝ) (H : ℕ → ℝ), U.length=m → Lobe.measured d U V →
    (∀ i≤n, |powers U i-H i|≤E i) → |powers U (n+1)-Lobe.combine n p H V|≤A

theorem both_orders (h : Budget p 1 d A) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1)
    (hw : |x-y|≤d) : |p.eval x-p.eval y|≤A := by
  rcases le_total x y with he|he
  · rw [abs_sub_comm]
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)] at hw
    exact h _ _ hx.1 he hy.2 hw
  rw [abs_of_nonneg (sub_nonneg.mpr he)] at hw
  exact h _ _ hy.1 he hx.2 hw

theorem paid (hp : Lobe.admissible n p) (hb : Budget p 1 d A) (hd : Lobe.measured d U V)
    (he : ∀ i≤n, |powers U i-H i|≤E i) :
    |powers U (n+1)-Lobe.combine n p H V|≤U.length*A+Lobe.surcharge n p E := by
  rw [←Lobe.recovers hp U,Lobe.combine,Lobe.combine,sub_sub_sub_comm]
  exact (abs_sub ..).trans (add_le_add
    (Lobe.transmit hd fun _ hx _ hy h => both_orders hb hx hy h) (Lobe.spent _ he))

theorem corrected (hn : 1≤n) (h : Eligible n d) (hd : Lobe.measured d U V) :
    |powers U (n+1)-Lobe.combine n (design n d) (powers U) V|≤U.length*amount n d := by
  have hu := paid (design_monic hn h.1) ((designed_iff hn h.1).mpr h) hd
    (H:=powers U) (E:=fun _ => 0) (by simp)
  simpa [Lobe.surcharge] using hu

theorem replica (m : ℕ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hw : |x-y|≤d) :
    Lobe.measured d (List.replicate m x) (List.replicate m y) := by
  induction m with
  | zero => exact .nil
  | succ m ih =>
    rw [List.replicate_succ,List.replicate_succ]
    exact .cons ⟨hx,hy,hw⟩ ih

def shifted (p : ℝ[X]) (E H : ℕ → ℝ) (i : ℕ) :=
  H i + if 0≤p.coeff i then E i else -E i

theorem shift_valid (he : ∀ i≤n, 0≤E i) (p : ℝ[X]) (H : ℕ → ℝ) :
    ∀ i≤n, |H i-shifted p E H i|≤E i := by
  intro i hi
  rw [shifted]
  split <;> simp [abs_of_nonneg (he i hi)]

theorem shift_exact (p : ℝ[X]) (n : ℕ) (E H : ℕ → ℝ) :
    Lobe.lowerSum n p (shifted p E H)-Lobe.lowerSum n p H=Lobe.surcharge n p E := by
  rw [Lobe.lowerSum,Lobe.lowerSum,Lobe.surcharge,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [shifted]
  split
  · rename_i h;rw [abs_of_nonneg h];ring
  rename_i h
  rw [abs_of_neg (lt_of_not_ge h)]
  ring

theorem replica_loss (hp : Lobe.admissible n p) (m : ℕ) (x y : ℝ) (E : ℕ → ℝ) :
    powers (List.replicate m x) (n+1)-Lobe.combine n p
      (shifted p E (powers (List.replicate m x))) (List.replicate m y)=
    m*(p.eval x-p.eval y)+Lobe.surcharge n p E := by
  rw [←Lobe.recovers hp,Lobe.combine,Lobe.combine,
    ←shift_exact p n E (powers (List.replicate m x))]
  simp only [testSum,List.map_replicate,List.sum_replicate,nsmul_eq_mul]
  ring

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.both_orders
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.paid
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.corrected
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.replica
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.shift_valid
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.shift_exact
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.replica_loss
