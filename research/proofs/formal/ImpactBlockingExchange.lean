import ImpactBlockingField

/-! One-step refinement of a width basis. At most three previous cuts are retained.
The minimizing pair can be chosen by comparing the two minima and the two axes. -/
noncomputable section
namespace Kasumi.Impact.Envelope.Blocking
open Quadratic Set

variable {ι : Type*} {A : ι → Reading} {t τ σ p q u v : ℝ} {r s : Quote}

variable {K : Subfield ℝ} {b c : Basis (Cut ι)} {i : Cut ι}

def Over (K : Subfield ℝ) (b : Basis (Cut ι)) :=
  b.u ∈ K ∧ quoteOver K b.r ∧ weightOver K b.w

theorem seed_dir (t τ σ p q : ℝ) (A : ι → Reading) (a : ι × ι) :
    0 < (-1:ℝ)*(width t τ σ p q A (.inl a)).d := by
  norm_num [width,pairRow]

theorem coordinates_in (hk : Input K t τ σ p q A) (ht : 0 < t)
    (h : Optimal (width t τ σ p q A) (-1) b) :
    b.u ∈ K ∧ quoteOver K b.r := by
  exact support_over hk ht (f := indices b) h.1
    (right_ne_zero_of_mul h.2.ne')

theorem seed_in (hk : Input K t τ σ p q A) (ht : 0 < t) (a : ι × ι) :
    Over K (seed (width t τ σ p q A) (.inl a)) := by
  have he := initial (by positivity : 0 < 2*t) (curvature t τ σ p q A)
    (seed_dir t τ σ p q A a)
  obtain ⟨hu,hr⟩ := coordinates_in hk ht he
  exact ⟨hu,hr,K.one_mem,K.one_mem,K.one_mem⟩

theorem local_over (hk : Input K t τ σ p q A) (ht : 0 < t)
    (hs : Strict (width t τ σ p q A) v) (h : Optimal (width t τ σ p q A) (-1) b) :
    let Y := active (width t τ σ p q A) b
    ∃ w, Stationary Y b.u b.r w ∧ 0 < (-1:ℝ)*mass Y w ∧ weightOver K w := by
  let Y := active (width t τ σ p q A) b
  have hz : Curvature (2*t) Y := fun j => curvature t τ σ p q A (indices b j)
  have ht' : 0 ≤ 2*t := by positivity
  have hb := (exact_test ht' hz).mpr ⟨_,h.1⟩
  have hK : ∀ i, rowOver K (Y i) := fun i => width_in hk _
  obtain ⟨w,hw,hw'⟩ := extract_over hK (coordinates_in hk ht h).2 hb
  refine ⟨w,hw,?_,hw'⟩
  have hy : Strict Y v := by
    obtain ⟨s,he⟩ := hs
    exact ⟨s,fun i => he (indices b i)⟩
  have hm : 0 < (-1:ℝ)*mass Y (localWeights b.w) := h.2
  have hl := direction ht' hz h.1 hy
  have hh := direction ht' hz hw hy
  rw [neg_one_mul,neg_pos] at hm ⊢
  exact neg_of_mul_pos_left hh (neg_of_mul_pos_right hl hm.le).le

theorem pivot_in (hk : Input K t τ σ p q A) (ht : 0 < t)
    (hs : Strict (width t τ σ p q A) v) (h : Optimal (width t τ σ p q A) (-1) b)
    (hi : eval (width t τ σ p q A i) b.u b.r < 0) :
    ∃ c, Exchange (width t τ σ p q A) (-1) b i c ∧ Over K c := by
  obtain ⟨c,hc⟩ := pivot_exists (by positivity : 0 < 2*t)
    (curvature t τ σ p q A) hs h hi
  obtain ⟨w,hw,hm,hk'⟩ := local_over hk ht hs hc.optimal
  obtain ⟨hu,hr⟩ := coordinates_in hk ht hc.optimal
  refine ⟨⟨c.u,c.r,reindex (indices c) w⟩,
    ⟨hi,optimal_local (g := indices c) hw hm,hc.retained,?_⟩,hu,hr,hk'⟩
  intro j
  fin_cases j
  · exact hc.support w.i
  · exact hc.support w.j
  exact hc.support w.k

def Least (Z : Cut ι → Row) (u : ℝ) (r : Quote) (i : Cut ι) :=
  ∀ j, eval (Z i) u r ≤ eval (Z j) u r

theorem three_tests {a b : ι} (h : Minima t τ σ A r a b) (u p q : ℝ) :
    let Z := width t τ σ p q A
    ∃ i, (i = .inl (a,b) ∨ i = .inr false ∨ i = .inr true) ∧ Least Z u r i := by
  let Z := width t τ σ p q A
  let f : Fin 3 → Cut ι := ![.inl (a,b),.inr false,.inr true]
  obtain ⟨i,hi⟩ := minimum (fun i => eval (Z (f i)) u r)
  refine ⟨f i,?_,?_⟩
  · fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    exact Or.inr (Or.inr rfl)
  rintro (⟨j,k⟩|(_|_))
  · exact (hi 0).trans (worst_pair h j k)
  · exact hi 1
  exact hi 2

end Kasumi.Impact.Envelope.Blocking
#print axioms Kasumi.Impact.Envelope.Blocking.seed_dir
#print axioms Kasumi.Impact.Envelope.Blocking.coordinates_in
#print axioms Kasumi.Impact.Envelope.Blocking.seed_in
#print axioms Kasumi.Impact.Envelope.Blocking.local_over
#print axioms Kasumi.Impact.Envelope.Blocking.pivot_in
#print axioms Kasumi.Impact.Envelope.Blocking.three_tests
