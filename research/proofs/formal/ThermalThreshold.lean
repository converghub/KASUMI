import ThermalDual
import ThermalRolle

/-! At the first underdetermined size, one pair attains the sharp
noiseless radius for every linear target. The same spectra are
distinguishable at every positive unsampled time. -/
noncomputable section
namespace Kasumi.Thermal
open Finset PhaseAffine

variable {I J : Type*} [Fintype I] [Fintype J]

/-- With fewer observations than degrees of freedom, separate two
spectra by a unit box functional while keeping every reading fixed. -/
theorem box_witness (A : J → I → ℝ) (hc : Fintype.card J + 1 < Fintype.card I) :
    ∃ (p q f : I → ℝ), Prob p ∧ Prob q ∧ (∀ j, see A p j = see A q j) ∧
      dot p f - dot q f = 2 ∧ ∀ i, |f i| ≤ 1 := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let B := PhaseAffine.lift (fun i j => A j i)
  have h : ¬ Function.Injective B := by
    intro hi
    have hle := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,Module.finrank_self] at hle
    omega
  unfold Function.Injective at h
  push_neg at h
  obtain ⟨x,y,he,hn⟩ := h
  let w := x-y
  have hw : B w = 0 := by rw [show w = x-y from rfl,map_sub,he,sub_self]
  have hz : ∑ i, w i = 0 := congrArg Prod.fst hw
  have hm (j) : dot w (A j) = 0 := congrFun (congrArg Prod.snd hw) j
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hs : 0 < ∑ i, |w i| := sum_pos' (fun _ _ => abs_nonneg _)
    ⟨i,mem_univ _,abs_pos.mpr (sub_ne_zero.mpr hi)⟩
  obtain ⟨p,q,hp,hq,hd⟩ := padded_pair w _ hz hs le_rfl
  let f := fun i => if 0 ≤ w i then (1:ℝ) else -1
  refine ⟨p,q,f,hp,hq,?_,?_,?_⟩
  · intro j
    exact sub_eq_zero.mp (by unfold see; rw [hd,hm,mul_zero,zero_div])
  · have hf : dot w f = ∑ i, |w i| := by
      refine sum_congr rfl fun j _ => ?_
      by_cases h : 0 ≤ w j
      · simp [f,h,abs_of_nonneg h]
      · simp [f,h,abs_of_neg (lt_of_not_ge h)]
    rw [hd,hf,mul_div_cancel_right₀ _ hs.ne']
  · intro j
    unfold f
    split <;> norm_num

theorem box_bound {p f : I → ℝ} (hp : Prob p) (hf : ∀ i, |f i| ≤ 1) : |dot p f| ≤ 1 := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [←hp.2]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (hp.1 i)]
  exact mul_le_of_le_one_right (hp.1 i) (hf i)

variable {L : I → ℝ} {t : J → ℝ}

def samplePlus (t : J → ℝ) (T : ℝ) : Option J → ℝ
  | some j => t j
  | none => T

theorem affine_signal {K : Type*} [Fintype K] {u b : K → ℝ} {a : ℝ}
    {p f : I → ℝ} (hp : Prob p) (hf : ∀ i, f i = a + dot b (fun j => response (L i) (u j))) :
    dot p f = a + ∑ j, b j * signal L p (u j) := by
  simp only [dot,hf,signal,mul_add,sum_add_distrib,←sum_mul,hp.2,one_mul,mul_sum]
  rw [sum_comm]
  exact congrArg (a + ·) (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _)

/-- Adding any one new positive sample makes every target affine.
Across pairs agreeing on the old data, every gap is proportional to
the new sample gap, with the same multiplier for every such pair. -/
theorem one_gap (hL : Function.Injective L) (ht : ∀ j, 0 < t j) (hd : Function.Injective t)
    (hc : Fintype.card I = Fintype.card J + 2) {T : ℝ} (hT : 0 < T)
    (hn : ∀ j, t j ≠ T) (f : I → ℝ) :
    ∃ b : ℝ, ∀ p q, Prob p → Prob q →
      (∀ j, signal L p (t j) = signal L q (t j)) →
      dot p f - dot q f = b * (signal L p T - signal L q T) := by
  have hp : ∀ j, 0 < samplePlus t T j := by
    rintro (_|j)
    · exact hT
    · exact ht j
  have hi : Function.Injective (samplePlus t T) := by
    rintro (_|i) (_|j) he
    · rfl
    · exact (hn j he.symm).elim
    · exact (hn i he).elim
    · exact congrArg some (hd he)
  have hs : Fintype.card I ≤ Fintype.card (Option J) + 1 := by
    rw [Fintype.card_option,hc]
  obtain ⟨a,b,hf⟩ := synthesis hL hp hi hs f
  refine ⟨b none,fun p q h₁ h₂ he => ?_⟩
  rw [affine_signal h₁ hf,affine_signal h₂ hf,Fintype.sum_option,Fintype.sum_option]
  simp only [samplePlus,he]
  ring

theorem frontier (hL : Function.Injective L) (ht : ∀ j, 0 < t j) (hd : Function.Injective t)
    (hc : Fintype.card I = Fintype.card J + 2) :
    ∃ p q, Prob p ∧ Prob q ∧ (∀ j, signal L p (t j) = signal L q (t j)) ∧
      (∀ T : ℝ, 0 < T → (∀ j, t j ≠ T) → signal L p T ≠ signal L q T) ∧
      (∀ f : I → ℝ, PairBound (fun j i => response (L i) (t j)) 0 f (|dot p f - dot q f|/2)) := by
  obtain ⟨p,q,f,hp,hq,he,hf,hu⟩ :=
    box_witness (fun j i => response (L i) (t j)) (by omega)
  have eq (j) : signal L p (t j) = signal L q (t j) := he j
  refine ⟨p,q,hp,hq,eq,?_,?_⟩
  · intro T hT hn hm
    obtain ⟨b,hb⟩ := one_gap hL ht hd hc hT hn f
    have h := hb p q hp hq eq
    rw [hf,hm,sub_self,mul_zero] at h
    norm_num at h
  intro g u v h₁ h₂ he'
  have eq' (j) : signal L u (t j) = signal L v (t j) :=
    sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [Pi.zero_apply,mul_zero] using he' j))
  let T := (∑ j, t j) + 1
  have hT : 0 < T := add_pos_of_nonneg_of_pos (sum_nonneg fun j _ => (ht j).le) one_pos
  have hn (j) : t j ≠ T :=
    ne_of_lt (lt_add_of_le_of_pos (single_le_sum (f:=t) (fun i _ => (ht i).le) (mem_univ j)) one_pos)
  obtain ⟨a,ha⟩ := one_gap hL ht hd hc hT hn f
  obtain ⟨b,hb⟩ := one_gap hL ht hd hc hT hn g
  have ha' := ha p q hp hq eq
  rw [hf] at ha'
  have hap : 0 < |a| := abs_pos.mpr (by intro h; rw [h,zero_mul] at ha'; norm_num at ha')
  have hm : |signal L u T - signal L v T| ≤ |signal L p T - signal L q T| := by
    apply le_of_mul_le_mul_left _ hap
    rw [←abs_mul,←abs_mul,←ha',←ha u v h₁ h₂ eq']
    apply (abs_sub _ _).trans
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [box_bound h₁ hu,box_bound h₂ hu]
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ),hb u v h₁ h₂ eq',hb p q hp hq eq,
    abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)

/-- Move a distribution between finite catalogues by adding its masses
on the fibres. -/
theorem shift_catalogue {K : Type*} [Fintype K] (L : I → ℝ) (e : K → I) {p : K → ℝ}
    (hp : Prob p) : ∃ q, Prob q ∧ ∀ T, signal L q T = signal (L ∘ e) p T := by
  classical
  let q (i : I) := ∑ k, if e k = i then p k else 0
  refine ⟨q,⟨fun i => sum_nonneg fun k _ => ite_nonneg (hp.1 k) le_rfl,?_⟩,?_⟩
  · unfold q
    rw [sum_comm]
    simp [hp.2]
  · intro T
    simp only [signal,dot,q,sum_mul]
    rw [sum_comm]
    simp [ite_mul]

/-- Any larger catalogue contains a pair indistinguishable at the entire
schedule and distinguishable everywhere else at positive times. -/
theorem undersampled (hL : Function.Injective L) (ht : ∀ j, 0 < t j) (hd : Function.Injective t)
    (hc : Fintype.card J + 2 ≤ Fintype.card I) :
    ∃ p q, Prob p ∧ Prob q ∧ (∀ j, signal L p (t j) = signal L q (t j)) ∧
      ∀ T : ℝ, 0 < T → (∀ j, t j ≠ T) → signal L p T ≠ signal L q T := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α:=Fin (Fintype.card J + 2)) (β:=I) (by simpa using hc)
  obtain ⟨u,v,hu,hv,he,hn,_⟩ := frontier (hL.comp e.injective) ht hd (Fintype.card_fin _)
  obtain ⟨p,hp,h₁⟩ := shift_catalogue L e hu
  obtain ⟨q,hq,h₂⟩ := shift_catalogue L e hv
  refine ⟨p,q,hp,hq,fun j => ?_,fun T hT h => ?_⟩
  · rw [h₁,h₂,he]
  · rw [h₁,h₂]
    exact hn T hT h

end Kasumi.Thermal
#print axioms Kasumi.Thermal.box_witness
#print axioms Kasumi.Thermal.box_bound
#print axioms Kasumi.Thermal.affine_signal
#print axioms Kasumi.Thermal.one_gap
#print axioms Kasumi.Thermal.frontier
#print axioms Kasumi.Thermal.shift_catalogue
#print axioms Kasumi.Thermal.undersampled
