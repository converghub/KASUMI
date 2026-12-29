import FreeSparse
import ThermalMain

/-! Arbitrarily narrow bands contain a quantitative obstruction to
predicting heat. The two sparse spectra fit the same graph, and the
graph can be selected before the observation times. -/
noncomputable section
namespace Kasumi.Thermal.Free
open Finset Grid Polynomial
open StiffPhase (EOS)

variable {s m : ℕ} {D : Set ℝ} {a h b T : ℝ} {t : Fin m → ℝ}

/-- The extremal gap at `−1` forces the two endpoint polynomials to have
disjoint even and odd supports. -/
theorem endpoint_parity {n : ℕ} {p q : Fin n → ℝ} (hp : Prob p) (hq : Prob q)
    (he : eval (-1) (poly p) - eval (-1) (poly q) = 2) :
    (∀ i, i.val % 2 ≠ 0 → p i = 0) ∧ (∀ i, i.val % 2 ≠ 1 → q i = 0) := by
  have h (i : Fin n) (_ : i ∈ univ) :
      p i * (-1:ℝ)^i.val - q i * (-1:ℝ)^i.val ≤ p i + q i := by
    rcases neg_one_pow_eq_or ℝ i.val with h | h <;> rw [h] <;> linarith [hp.1 i,hq.1 i]
  have hall := (sum_eq_sum_iff_of_le h).mp (by
    rw [sum_sub_distrib,sum_add_distrib,hp.2,hq.2,← evaluate,← evaluate,he]
    norm_num)
  constructor
  · intro i hi
    have hh := hall i (mem_univ _)
    rw [neg_one_pow_eq_ite,if_neg (mt Nat.even_iff.mp hi)] at hh
    linarith
  · intro i hi
    have hh := hall i (mem_univ _)
    rw [neg_one_pow_eq_ite,if_pos (Nat.even_iff.mpr (by omega))] at hh
    linarith

/-- A single pair witnesses the entire error curve. The spectrum may have
up to `m+2` available rates but each history uses at most `s` of them. -/
theorem sparse_witness (hL : ∀ i, Grid.rates m a h i ∈ D) (hh : 0 < h)
    (hn : m+2 ≤ 2*s) (t : Fin m → ℝ) :
    ∃ p q, Prob p ∧ Prob q ∧ Sparse s D (signal (Grid.rates m a h) p) ∧
      Sparse s D (signal (Grid.rates m a h) q) ∧
      (∀ j, signal (Grid.rates m a h) p (t j) = signal (Grid.rates m a h) q (t j)) ∧
      ∀ T, 0 ≤ T → |signal (Grid.rates m a h) p T - signal (Grid.rates m a h) q T| =
        2 * radius a h t T := by
  let x := fun j => arg h (t j)
  have hx (j) : 0 < x j := arg_pos _ _
  obtain ⟨p,q,hp,hq,he⟩ := endpoints x hx
  obtain ⟨h₁,h₂⟩ := endpoint_parity hp hq ((he _).trans (form_neg_one hx))
  refine ⟨p,q,hp,hq,sparse_parity hL hp hn 0 h₁,sparse_parity hL hq hn 1 h₂,
    fun j => ?_,fun T hT => ?_⟩
  · have e := sub_eq_zero.mp ((he _).trans (form_root x j))
    rw [signal,signal,transfer _ _ _ hp,transfer _ _ _ hq,e]
  · rw [signal,signal,distance _ _ _ hp hq,he]
    exact width a hh t hT

def pitch (m : ℕ) (a b : ℝ) := (b-a)/((m:ℝ)+1)

theorem band (m : ℕ) (hab : a < b) :
    0 < pitch m a b ∧ ∀ i, Grid.rates m a (pitch m a b) i ∈ Set.Icc a b := by
  have hd : 0 < (m:ℝ)+1 := by positivity
  have hh : 0 < pitch m a b := div_pos (sub_pos.mpr hab) hd
  refine ⟨hh,fun i => ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le),?_⟩⟩
  have hi : (i.val:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have he : ((m:ℝ)+1) * pitch m a b = b-a := mul_div_cancel₀ _ hd.ne'
  unfold Grid.rates
  linarith only [he,mul_le_mul_of_nonneg_right hi hh.le]

/-- There is an estimator based on the supplied scalar readings alone.
This statement does not assume an algorithm that knows the active rates. -/
def CanRead {J : Type*} (s : ℕ) (D : Set ℝ) (t : J → ℝ) (T : ℝ) :=
  ∃ R : (J → ℝ) → ℝ, ∀ H, Sparse s D H → R (H ∘ t) = H T

theorem canRead_iff {J : Type*} {u : J → ℝ} :
    CanRead s D u T ↔
    ∀ H G, Sparse s D H → Sparse s D G → (∀ j, H (u j) = G (u j)) → H T = G T := by
  classical
  constructor
  · rintro ⟨R,h⟩ H G hH hG he
    rw [← h H hH,← h G hG,show H ∘ u = G ∘ u by exact funext he]
  · intro h
    let P := fun y => ∃ H, Sparse s D H ∧ H ∘ u = y
    refine ⟨fun y => if hy : P y then Classical.choose hy T else 0,fun H hH => ?_⟩
    have hy : P (H ∘ u) := ⟨H,hH,rfl⟩
    simp only [dif_pos hy]
    exact h _ H (Classical.choose_spec hy).1 hH (congrFun (Classical.choose_spec hy).2)

/-- The exact count for any allowed set containing a nontrivial band. -/
theorem sparse_threshold (hab : a < b) (hD : Set.Icc a b ⊆ D) (ht : ∀ j, 0 < t j)
    (hd : Function.Injective t) (hT : 0 < T) (hnew : ∀ j, t j ≠ T) :
    CanRead s D t T ↔ 2*s ≤ m+1 := by
  rw [canRead_iff]
  constructor
  · intro h
    by_contra! hn
    obtain ⟨hh,hL⟩ := band m hab
    obtain ⟨p,q,_,_,h₁,h₂,he,hw⟩ := sparse_witness (fun i => hD (hL i)) hh (by omega : m+2 ≤ 2*s) t
    have hw' := hw T hT.le
    rw [h _ _ h₁ h₂ he,sub_self,abs_zero] at hw'
    linarith only [hw',radius_pos a hh hT hnew]
  · intro hn H G hH hG he
    exact sparse_unique ht hd (by simpa [two_mul] using hn) hH hG he T hT.le

/-- Choose a positive graph using only the band and the sample budget.
Every schedule admits a pair on that same graph, with a common entire
side record, distinct sparse spectra and the stated joint gap curve. -/
theorem sparse_flows (ha : 0 < a) (hab : a < b) (hD : Set.Icc a b ⊆ D) (hn : m+2 ≤ 2*s) :
    ∃ k, Design (Grid.rates m a (pitch m a b)) k ∧
      ∀ (g : Phase (Fin (m+2)) → EOS) (M : ℝ), (∀ i, (g i).cv = 1) → 0 ≤ M →
      ∀ t : Fin m → ℝ, (∀ j, 0 < t j) →
      ∃ u v, Realized g M k u ∧ Realized g M k v ∧ read g u = read g v ∧
        ∀ x, Sparse s D (cumulative k u x) ∧ Sparse s D (cumulative k v x) ∧
          (∀ j, cumulative k u x (t j) = cumulative k v x (t j)) ∧
          ∀ T, 0 ≤ T → |cumulative k u x T - cumulative k v x T| =
            2 * radius a (pitch m a b) t T := by
  obtain ⟨hh,hL⟩ := band m hab
  obtain ⟨k,hk⟩ := design _ (fun i => ha.trans_le (hL i).1)
  refine ⟨k,hk,fun g M hc hM t ht => ?_⟩
  obtain ⟨p,q,hp,hq,h₁,h₂,he,hw⟩ := sparse_witness (fun i => hD (hL i)) hh hn t
  obtain ⟨u,v,hu,hv,hr,hu',hv'⟩ := twins hk hc hM hp hq
  refine ⟨u,v,hu,hv,hr,fun x => ⟨?_,?_,fun j => ?_,fun T hT => ?_⟩⟩
  · obtain ⟨A,r,hA,hp',he'⟩ := h₁
    exact ⟨A,r,hA,hp',fun T hT => (hu' x T hT).trans (he' T hT)⟩
  · obtain ⟨A,r,hA,hp',he'⟩ := h₂
    exact ⟨A,r,hA,hp',fun T hT => (hv' x T hT).trans (he' T hT)⟩
  · rw [hu' _ _ (ht j).le,hv' _ _ (ht j).le,he]
  · rw [hu' _ _ hT,hv' _ _ hT,hw T hT]

end Kasumi.Thermal.Free
#print axioms Kasumi.Thermal.Free.endpoint_parity
#print axioms Kasumi.Thermal.Free.sparse_witness
#print axioms Kasumi.Thermal.Free.band
#print axioms Kasumi.Thermal.Free.canRead_iff
#print axioms Kasumi.Thermal.Free.sparse_threshold
#print axioms Kasumi.Thermal.Free.sparse_flows
