import ExtraLowerCup
import ExtraLowerCurl

noncomputable section
namespace Kasumi.Grid.Extra
open Finset Large Real
variable {h w : ℕ} [NeZero h] [NeZero w]


namespace Cup
open Large.Phase
variable {I : Type} [DecidableEq I] [Fintype I] {σ : I → I} {g : I → ℝ}
  {D d κ : ℝ}

def factor (κ : ℝ) := (328+543*κ)/1000

set_option maxHeartbeats 500000 in
theorem integrate (hs : Function.Involutive σ) (hg : ∀ i, g (σ i) = -g i)
    (hn : 5000 ≤ Fintype.card I) (ht : Ready g D d) (hc : Slow.ReadyLow g D d κ) (k : ℕ) :
    mass univ k (fun A => max 0 (1+((∑ i ∈ A, g i)-D))) ≤
      (Fintype.card I).choose k * ((factor κ)*exp (-d)) := by
  let M := ((Fintype.card I).choose k:ℝ)*exp (D-d)
  let w (A : Finset I) := exp (∑ i ∈ A, g i)
  let f (b : ℕ) (A : Finset I) := w A*pulse (3/5*((∑ i ∈ A, g i)-(D-1+b/60)))
  have hm : mass univ k w ≤ M := dc hs hg hn ht k
  have hp (b : ℕ) : mass univ k (f b) ≤ M*(206/1000+35/100*κ) :=
    Slow.pulse_avg hs hg hn ht hc k (D-1+b/60)
  have hu : 0 ≤ M := by unfold M; positivity
  have he (A : Finset I) :
      max 0 (1+((∑ i ∈ A, g i)-D)) ≤
        exp (-D)*((80*w A + 9864*f 58 A + 3961*f 153 A + 1254*f 244 A + 351*f 332 A +
          79*f 407 A)/10000) := by
    refine (tangent _).trans_eq ?_
    unfold roof f w
    rw [sub_eq_add_neg (∑ i ∈ A, g i) D,exp_add]
    have hg (b : ℕ) : 3/5*((∑ i ∈ A, g i)-(D-1+b/60)) = 3/5*((∑ i ∈ A, g i)+ -D+1)-b/100 := by ring
    simp only [hg]
    ring
  rw [mass]
  refine (sum_le_sum (fun A _ => he A)).trans ?_
  simp only [← mul_sum,← sum_div,sum_add_distrib]
  have hM : exp (-D)*M = ((Fintype.card I).choose k:ℝ)*exp (-d) := by
    unfold M
    rw [mul_left_comm,← exp_add,show -D+(D-d) = -d by ring]
  have hx : ((Fintype.card I).choose k:ℝ) * ((factor κ)*exp (-d)) = exp (-D)*(M*(factor κ)) :=
    by rw [← mul_assoc (exp (-D)),hM]; ring
  rw [hx]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  unfold mass at hm hp
  obtain ⟨r,_,hr⟩ := hc.2
  have hk := mul_nonneg hu ((exp_pos _).le.trans hr)
  unfold factor
  linarith only [hm,hu,hp 58,hp 153,hp 244,hp 332,hp 407,hk]

open Band
variable {t R : ℝ} {w : I → ℝ}

def Focus (w : I → ℝ) (t R d κ : ℝ) :=
  Slow.ReadyLow (fun i => 2*t*w i) (t*R) d κ

omit [DecidableEq I] in
theorem Focus.perm (hc : Focus w t R d κ) (e : Equiv.Perm I) :
    Focus (fun i => w (e i)) t R d κ := by
  have he : Potential.energy univ (fun i => Slow.slice (2*t*w (e i))) =
      Potential.energy univ (fun i => Slow.slice (2*t*w i)) :=
    Equiv.sum_comp e (fun i => Tilt.price (Slow.slice (2*t*w i)/2))
  unfold Focus Slow.ReadyLow at hc ⊢
  dsimp only
  rw [he]
  exact hc

theorem fee (h : Bound w t R d) (hc : Focus w t R d κ) (p : ℕ) {u : ℝ} (hu : |u| = t) :
    mass univ p (fun A => max 0 (1+(u*signal w A-t*R))) ≤
      (Fintype.card I).choose p * ((factor κ)*exp (-d)) := by
  let f := fun i => 2*u*w i
  obtain ⟨σ,hs,hf⟩ := h.skew
  have hn (i : I) : f (σ i) = -f i := by simp only [f,hf,mul_neg]
  have ht : Phase.Ready f (t*R) d := by
    intro a ha
    have he : Phase.effort f a = Phase.effort (fun i => 2*t*w i) a := by
      apply sum_congr rfl
      intro i _
      dsimp only [f]
      rw [← hu]
      rcases le_total 0 u with h|h
      · rw [abs_of_nonneg h]
      rw [abs_of_nonpos h,mul_neg,neg_mul,Phase.trim_neg,neg_div,Tilt.price_neg]
    rw [he]
    exact h.ready a ha
  have hh : Slow.ReadyLow f (t*R) d κ := by
    have he : Potential.energy univ (fun i => Slow.slice (f i)) =
        Potential.energy univ (fun i => Slow.slice (2*t*w i)) := by
      apply sum_congr rfl
      intro i _
      dsimp only [f]
      rw [← hu]
      rcases le_total 0 u with h|h
      · rw [abs_of_nonneg h]
      rw [abs_of_nonpos h,mul_neg,neg_mul,Slow.slice_neg,neg_div,Tilt.price_neg]
    unfold Slow.ReadyLow
    rw [he]
    exact hc
  have hind (A : Finset I) (i : I) : u*(w i * signs A i) =
      (if i ∈ A then f i else 0) - u*w i := by
    unfold signs f
    split <;> ring
  have he (A : Finset I) : u*signal w A = ∑ i ∈ A, f i := by
    rw [signal,mul_sum]
    simp_rw [hind]
    rw [sum_sub_distrib,sum_ite_mem univ A f,univ_inter,← mul_sum univ w u,h.zero,mul_zero,sub_zero]
  simp_rw [he]
  exact integrate hs hn h.large ht hh p

end Cup

end Kasumi.Grid.Extra
#print axioms Kasumi.Grid.Extra.Cup.integrate
#print axioms Kasumi.Grid.Extra.Cup.fee
