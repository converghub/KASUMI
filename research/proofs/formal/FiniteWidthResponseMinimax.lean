import FiniteWidthResponseDiagonal

/-! Exact floor with the polynomial-dependent surcharge, sharp noiseless threshold for arbitrary raw rules, and strict improvement at the same sensor tolerance. -/
noncomputable section
namespace Kasumi.Buried.Moment.Higher.FiniteWidth
open Polynomial Finset Set Real
open scoped Polynomial Topology
variable {n N i j m k : ℕ} {x y z r d v A B : ℝ} {p q : ℝ[X]}

open Optic
variable {E : ℕ → ℝ} {R : List ℝ → ℝ}

def centered (n : ℕ) (d : ℝ) := totals (endpoints (design n (2*d)) d)

theorem centered_bound (hn : 1≤n) (h : Eligible n (2*d)) (m : ℕ) (E : ℕ → ℝ) :
    Responds n m d E (design n (2*d)) (centered n d)
      (m*(amount n (2*d)/2)+Lobe.surcharge n (design n (2*d)) E) :=
  response_total (design_monic hn h.1) (response_formula hn h) _ _

theorem centered_floor (hn : 1≤n) (hd : 2*d∈Ioo (0:ℝ) 1) (hp : Lobe.admissible n p)
    (hm : 0<m) (he : ∀ i≤n, 0≤E i) (h : Responds n m d E p R A) :
    m*(amount n (2*d)/2)+Lobe.surcharge n p E≤A :=
  (le_sub_iff_add_le.mp ((le_div_iff₀' (by positivity : 0<(m:ℝ))).mp
    (response_floor hn hd hp (diagonal_forced hp hm he h))))

theorem centered_family (hn : 1≤n) (hd : 2*d∈Ioo (0:ℝ) 1) (hp : Lobe.admissible n p)
    (hm : 0<m) (he : ∀ i≤n, 0≤E i) :
    (∃ R, Responds n m d E p R (m*(amount n (2*d)/2)+Lobe.surcharge n p E)) ↔
    Eligible n (2*d) ∧ ∃ c : ℝ, p=design n (2*d)+C c := by
  rw [equivalent_box hp hm (by linarith only [hd.1]) he,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  exact exact_family hn hd hp

theorem centered_minimax (hn : 1≤n) (hm : 0<m) (h : Eligible n (2*d)) :
    IsLeast {A : ℝ | ∃ p R, Lobe.admissible n p ∧ Responds n m d (fun _ => 0) p R A}
      (m*(amount n (2*d)/2)) := by
  refine ⟨⟨_,centered n d,design_monic hn h.1,?_⟩,?_⟩
  · simpa [Lobe.surcharge] using centered_bound hn h m (fun _ => 0)
  rintro _ ⟨_,_,hp,hu⟩
  simpa [Lobe.surcharge] using centered_floor hn h.1 hp hm (fun _ _ => le_rfl) hu

theorem centered_cutoff (hn : 1≤n) (hm : 0<m) (hr : Critical n r)
    (hd : 2*d∈Ioo (0:ℝ) 1) :
    IsLeast {A : ℝ | ∃ p R, Lobe.admissible n p ∧ Responds n m d (fun _ => 0) p R A}
      (m*(amount n (2*d)/2)) ↔ 2*d≤r/(1+r) := by
  rw [←critical_width hn hr hd]
  refine ⟨?_,centered_minimax hn hm⟩
  rintro ⟨⟨p,R,hp,h⟩,_⟩
  refine ((centered_family hn hd hp hm (E:=fun _ => 0) (fun _ _ => le_rfl)).mp ⟨R,?_⟩).1
  simpa [Lobe.surcharge] using h

theorem strict_improvement (hn : 1≤n) (hd : 2*d∈Ioo (0:ℝ) 1) :
    amount n (2*d)/2<amount n d := by
  have hp : 0<d := by linarith only [hd.1]
  rw [amount,effective,amount,effective,show (Lobe.lip n:ℝ)*(2*d*(1-2*d)^n)/2=
    (Lobe.lip n:ℝ)*(d*(1-2*d)^n) by ring]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (pow_lt_pow_left₀
    (by linarith only [hp]) (sub_nonneg.mpr hd.2.le) (by omega)) hp) (Lobe.lip_pos _)

end Kasumi.Buried.Moment.Higher.FiniteWidth
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_bound
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_floor
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_family
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_minimax
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.centered_cutoff
#print axioms Kasumi.Buried.Moment.Higher.FiniteWidth.strict_improvement
