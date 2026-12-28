import ExtraLowerMedian

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]
namespace Multi
open Cert
open OrderLaw.Oracle (Reads)
variable {I V : Type} [DecidableEq I] {u : ℝ} {k n q m : ℕ}

def sample (n q : ℕ) (s : Book) : Book :=
  s.map fun b => ⟨b.x,b.w*n.choose (q+b.x)⟩

def posterior (n q k : ℕ) (s : Book) (t : ℕ → ℕ) :=
  ∑ j ∈ range (k+1), k.choose j * credit (count (t j) (sample (n-k) (q-j) s))

theorem posterior_zero (n q : ℕ) (s : Book) (t : ℕ → ℕ) :
    posterior n q 0 s t = credit (count (t 0) (sample n q s)) := by
  simp [posterior]

theorem posterior_step (n q k : ℕ) (s : Book) (t : ℕ → ℕ) :
    posterior (n+1) (q+1) (k+1) s t =
      posterior n (q+1) k s t + posterior n q k s (fun i => t (i+1)) := by
  simp only [posterior,Nat.add_sub_add_right]
  rw [pascal]
  simp only [Nat.add_sub_add_right]

def risk (u : ℝ) (m q : ℕ) (U : Finset I) (f : Finset I → ℝ) (b : Row) :=
  (b.w:ℝ) * mass U (q+b.x) (fun A => |target u m b.x - f A|)

omit [DecidableEq I] in
theorem base (q m : ℕ) (U : Finset I) (s : Book) (f : Finset I → ℝ)
    (h : ∀ A, f A = f ∅) :
    total (payment u m (f ∅)) (sample U.card q s) = total (risk u m q U f) s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    simp only [total,sample,List.map_cons] at ih ⊢
    rw [ih]
    simp only [risk,payment,mass,h,sum_const,nsmul_eq_mul,card_powersetCard,Nat.cast_mul,mul_assoc]

theorem step (q m : ℕ) (U : Finset I) (s : Book) {i : I} (hi : i ∈ U)
    (a b d : Finset I → ℝ) (hb : ∀ A ⊆ U.erase i, a A = b A)
    (hd : ∀ A ⊆ U.erase i, a (insert i A) = d A) :
    total (risk u m (q+1) U a) s =
      total (risk u m (q+1) (U.erase i) b) s + total (risk u m q (U.erase i) d) s := by
  induction s with
  | nil => simp [total]
  | cons r s ih =>
    rw [total,total,total,ih]
    simp only [risk,show q+1+r.x = q+r.x+1 by omega,
      mass_step U hi (q+r.x) a b d hb hd (target u m r.x)]
    ring

theorem tree (U : Finset I) (s : Book) (t : ℕ → ℕ) (hn : k ≤ U.card) (hq : k ≤ q)
    {a : (V → ℝ) → ℝ} (ha : Reads k a)
    {r : Finset I → V → ℝ} (hr : OneSign r) (hu : 0 ≤ u) :
    u * posterior U.card q k s t ≤ total (risk u m q U (fun A => a (r A))) s := by
  induction k generalizing q U a r t with
  | zero =>
    rw [Reads] at ha
    rw [posterior_zero,← base q m U s _ (fun A => ha _ _)]
    exact credit_le hu _ _ _ _
  | succ k ih =>
    obtain ⟨i,hi,b,d,hb,hd,h₀,h₁⟩ := split_step ha hr
      (card_pos.mp (by omega : 0 < U.card))
    have hn' : U.card = (U.erase i).card+1 := by rw [card_erase_of_mem hi]; omega
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    rw [hn',posterior_step,Nat.cast_add,mul_add,
      step q m U s hi (fun A => a (r A)) (fun A => b (r A))
        (fun A => d (r (insert i A))) h₀ h₁]
    exact add_le_add (ih _ _ (by omega) (by omega) hb hr)
      (ih _ _ (by omega) (by omega) hd (hr.fix i))

end Multi

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Multi.tree
