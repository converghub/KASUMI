import ExtraLowerWindow
import ExtraLowerAggregate

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
namespace Multi
open Cert
variable {I V E : Type} [DecidableEq I] [Fintype I] [DecidableEq V] [Fintype E]
  {G : Net V E} {B : Finset V} {r : Finset I → V → ℝ}
  {n q k m j d a b c : ℕ} {s : Book} {t : ℕ → ℕ} {u D δ v : ℝ}

def verify (n q k j d m a b c : ℕ) (s : Book) (t : ℕ → ℕ) :=
  let w := count m (seed n q s)
  decide (a*w.count + b*w.cost < c*bill n q k j d s t)

theorem strict (hv : 0 < v)
    (ha : v*(D+(u*m-D)*δ) = a) (hb : v*(u*δ) = b) (hc : v*u = c)
    (hq : k ≤ q) (hs : ∀ b ∈ s, q+b.x+k ≤ n) (hj : j+d ≤ k)
    (hx : verify n q k j d m a b c s t = true) :
    price u D δ m (count m (sample n q s)) < u*posterior n q k s t := by
  simp only [verify,seed_eq,decide_eq_true_eq] at hx
  have ht := hx.trans_le (Nat.mul_le_mul_left c (bill_le s t hq hs hj))
  by_contra! he
  have hl := mul_le_mul_of_nonneg_left he hv.le
  rw [price,mul_add,← mul_assoc v,← mul_assoc v,← mul_assoc v,ha,hb,hc] at hl
  exact (not_le_of_gt ht) (by exact_mod_cast hl)

theorem barrier (hu : 0 ≤ u) (hD : D ≤ u*m) (hr : OneSign r)
    (hn : Fintype.card I = n) (hkn : k ≤ n) (hq : k ≤ q)
    (hs : ∀ b ∈ s, b.x ≤ 2*m ∧ q+b.x+k ≤ n)
    (hp : ∀ x ≤ 2*m, Plate G B r (q+x) (target u m x) δ)
    (hv : 0 < v) (ha : v*(D+(u*m-D)*δ) = a) (hb : v*(u*δ) = b) (hc : v*u = c)
    (hj : j+d ≤ k) (hx : verify n q k j d m a b c s t = true) :
    ¬RandomCan G B k D := by
  intro h
  have hx' : ∀ b ∈ s, b.x ≤ 2*m ∧ Plate G B r (q+b.x) (target u m b.x) δ :=
    fun i hi => ⟨(hs i hi).1,hp _ (hs i hi).1⟩
  have ht := bound h hu hD hr (by rwa [hn]) hq hx' t
  rw [hn] at ht
  exact not_le_of_gt (strict hv ha hb hc hq (fun i hi => (hs i hi).2) hj hx) ht

end Multi

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Multi.barrier
