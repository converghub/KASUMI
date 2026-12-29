import PhaseAffine

/-! Conditional estimation from a box of individual bounds and one exact
sum. The bounds may be signed. The realizations below belong to this
information set, which can be larger than a set of PDE solutions. -/
noncomputable section
namespace Kasumi.Coupled.Recovery
open Finset

variable {I : Type*} [Fintype I] {lo hi x y : I → ℝ} {B r : ℝ}

def Feasible (lo hi : I → ℝ) (B : ℝ) (x : I → ℝ) :=
  (∀ i, lo i ≤ x i ∧ x i ≤ hi i) ∧ ∑ i, x i = B

def Covers (lo hi : I → ℝ) (B : ℝ) (y : I → ℝ) (r : ℝ) :=
  ∀ x, Feasible lo hi B x → ∀ i, |y i - x i| ≤ r

def fits (lo hi : I → ℝ) (B : ℝ) :=
  (∀ i, lo i ≤ hi i) ∧ (∑ i, lo i) ≤ B ∧ B ≤ ∑ i, hi i

/-- A common interpolation factor constructs one compatible allocation.
When all widths vanish, the factor is zero by real division in Lean. -/
def fill (lo hi : I → ℝ) (B : ℝ) (i : I) :=
  lo i + ((B - ∑ j, lo j) / ((∑ j, hi j) - ∑ j, lo j)) * (hi i - lo i)

theorem fill_ok (h : fits lo hi B) : Feasible lo hi B (fill lo hi B) := by
  let a := (B - ∑ j, lo j)
  let b := (∑ j, hi j) - ∑ j, lo j
  have ha : 0 ≤ a := sub_nonneg.mpr h.2.1
  have hab : a ≤ b := sub_le_sub_right h.2.2 _
  have hb := ha.trans hab
  have hk : a/b ≤ 1 := by
    rcases hb.eq_or_lt with e|e
    · simp [←e]
    exact (div_le_one e).mpr hab
  constructor
  · intro i
    change lo i ≤ lo i + a/b * (hi i - lo i) ∧ lo i + a/b * (hi i - lo i) ≤ hi i
    have hw := sub_nonneg.mpr (h.1 i)
    exact ⟨le_add_of_nonneg_right (mul_nonneg (div_nonneg ha hb) hw),
      by linarith only [mul_le_of_le_one_left hw hk]⟩
  unfold fill
  rw [sum_add_distrib, ←mul_sum, sum_sub_distrib]
  change (∑ i, lo i) + a/b*b = B
  have he : a/b*b = a := by
    rcases hb.eq_or_lt with h0|h0
    · have hz : a = 0 := le_antisymm (hab.trans_eq h0.symm) ha
      simp [hz]
    exact div_mul_cancel₀ _ h0.ne'
  rw [he]
  unfold a
  ring

theorem feasible_iff : (∃ x, Feasible lo hi B x) ↔ fits lo hi B := by
  constructor
  · rintro ⟨x,hx,hb⟩
    exact ⟨fun i => (hx i).1.trans (hx i).2,
      (sum_le_sum fun i _ => (hx i).1).trans_eq hb,
      hb.symm.trans_le (sum_le_sum fun i _ => (hx i).2)⟩
  exact fun h => ⟨_,fill_ok h⟩

def lower (lo hi : I → ℝ) (B : ℝ) (i : I) :=
  max (lo i) (B - (∑ j, hi j) + hi i)

def upper (lo hi : I → ℝ) (B : ℝ) (i : I) :=
  min (hi i) (B - (∑ j, lo j) + lo i)

theorem tight (h : Feasible lo hi B x) (i : I) :
    lower lo hi B i ≤ x i ∧ x i ≤ upper lo hi B i := by
  classical
  have hl : ∑ j ∈ univ.erase i, lo j ≤ ∑ j ∈ univ.erase i, x j :=
    sum_le_sum fun j _ => (h.1 j).1
  have hu : ∑ j ∈ univ.erase i, x j ≤ ∑ j ∈ univ.erase i, hi j :=
    sum_le_sum fun j _ => (h.1 j).2
  rw [sum_erase_eq_sub (mem_univ i),sum_erase_eq_sub (mem_univ i),h.2] at hl hu
  exact ⟨max_le (h.1 i).1 (by linarith),le_min (h.1 i).2 (by linarith)⟩

theorem updated [DecidableEq I] (f : I → ℝ) (i : I) (z : ℝ) :
    (∑ j, Function.update f i z j) = z + ((∑ j, f j) - f i) := by
  rw [sum_update_of_mem (mem_univ i), ← erase_eq, sum_erase_eq_sub (mem_univ i)]

/-- Every point in the tightened coordinate interval is attained. -/
theorem coordinate (h : ∃ x, Feasible lo hi B x) (i : I) (z : ℝ) :
    (∃ x, Feasible lo hi B x ∧ x i = z) ↔ lower lo hi B i ≤ z ∧ z ≤ upper lo hi B i := by
  classical
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact tight hx i
  rintro ⟨hl,hu⟩
  obtain ⟨ha,hb⟩ := max_le_iff.mp hl
  obtain ⟨hc,hd⟩ := le_min_iff.mp hu
  have hw : fits (Function.update lo i z) (Function.update hi i z) B := by
    refine ⟨fun j => ?_,by rw [updated]; linarith,by rw [updated]; linarith⟩
    by_cases e : j = i
    · subst j
      rw [Function.update_self, Function.update_self]
    simpa [e] using (feasible_iff.mp h).1 j
  obtain ⟨x,hx,hb'⟩ := feasible_iff.mpr hw
  have hi' : x i = z := by
    have hh := hx i
    simp only [Function.update_self] at hh
    exact le_antisymm hh.2 hh.1
  refine ⟨x,⟨fun j => ?_,hb'⟩,hi'⟩
  by_cases e : j = i
  · simpa [e,hi'] using And.intro ha hc
  simpa [e] using hx j

/-- Exact simultaneous identification is possible precisely when
every tightened interval has zero width. -/
theorem unique_iff (h : ∃ x, Feasible lo hi B x) :
    (∃! x, Feasible lo hi B x) ↔ lower lo hi B = upper lo hi B := by
  constructor
  · rintro ⟨x,hx,uniq⟩
    funext i
    have hw := (tight hx i).1.trans (tight hx i).2
    obtain ⟨v,hv,ev⟩ := (coordinate h i _).mpr ⟨hw,le_rfl⟩
    obtain ⟨u,hu,eu⟩ := (coordinate h i _).mpr ⟨le_rfl,hw⟩
    rw [← eu, ← ev, uniq u hu, uniq v hv]
  intro e
  obtain ⟨x,hx⟩ := h
  refine ⟨x,hx,fun y hy => ?_⟩
  funext i
  have a := tight hx i
  have b := tight hy i
  rw [e] at a b
  exact le_antisymm (b.2.trans a.1) (a.2.trans b.1)

theorem covers_iff (h : ∃ x, Feasible lo hi B x) :
    Covers lo hi B y r ↔ ∀ i, upper lo hi B i - r ≤ y i ∧ y i ≤ lower lo hi B i + r := by
  constructor
  · intro hy i
    obtain ⟨x,hx⟩ := h
    have hw := (tight hx i).1.trans (tight hx i).2
    obtain ⟨v,hv,ev⟩ := (coordinate ⟨x,hx⟩ i _).mpr ⟨hw,le_rfl⟩
    obtain ⟨u,hu,eu⟩ := (coordinate ⟨x,hx⟩ i _).mpr ⟨le_rfl,hw⟩
    have h₁ := (abs_le.mp (hy v hv i)).1
    have h₂ := (abs_le.mp (hy u hu i)).2
    constructor <;> linarith
  intro hy x hx i
  obtain ⟨ha,hb⟩ := tight hx i
  obtain ⟨hu,hl⟩ := hy i
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem balance_iff (h : ∃ x, Feasible lo hi B x) :
    (∃ y, (∑ i, y i) = B ∧ Covers lo hi B y r) ↔
      fits (fun i => upper lo hi B i - r) (fun i => lower lo hi B i + r) B := by
  rw [← feasible_iff]
  exact exists_congr fun y => by rw [covers_iff h, and_comm]; rfl

variable [Nonempty I]

def independent (lo hi : I → ℝ) (B : ℝ) :=
  univ.sup' univ_nonempty (fun i => (upper lo hi B i - lower lo hi B i) / 2)

theorem half_le : independent lo hi B ≤ r ↔
    ∀ i, upper lo hi B i - r ≤ lower lo hi B i + r := by
  rw [independent, sup'_le_iff]
  constructor
  · intro hr i
    linarith only [hr i (mem_univ _)]
  intro hr i _
  linarith only [hr i]

theorem independent_optimal (h : ∃ x, Feasible lo hi B x) :
    (∃ y, Covers lo hi B y r) ↔ independent lo hi B ≤ r := by
  rw [half_le]
  constructor
  · rintro ⟨y,hy⟩ i
    have e := (covers_iff h).mp hy i
    exact e.1.trans e.2
  exact fun hr => ⟨_, (covers_iff h).mpr (fun i => ⟨le_rfl, hr i⟩)⟩

def radius (lo hi : I → ℝ) (B : ℝ) :=
  max (independent lo hi B)
    (max (((∑ i, upper lo hi B i) - B) / Fintype.card I)
      ((B - ∑ i, lower lo hi B i) / Fintype.card I))

/-- Sharp simultaneous error when the reported estimates must sum to B. -/
theorem optimal (h : ∃ x, Feasible lo hi B x) :
    (∃ y, (∑ i, y i) = B ∧ Covers lo hi B y r) ↔ radius lo hi B ≤ r := by
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [balance_iff h, radius, max_le_iff, max_le_iff, half_le,
    div_le_iff₀ hn, div_le_iff₀ hn]
  simp only [fits, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ]
  exact and_congr Iff.rfl (and_congr (by constructor <;> intro g <;> linarith)
    (by constructor <;> intro g <;> linarith))

def center (lo hi : I → ℝ) (B : ℝ) :=
  fill (fun i => upper lo hi B i - radius lo hi B)
    (fun i => lower lo hi B i + radius lo hi B) B

theorem center_ok (h : ∃ x, Feasible lo hi B x) :
    (∑ i, center lo hi B i) = B ∧ Covers lo hi B (center lo hi B) (radius lo hi B) := by
  have f := fill_ok ((balance_iff h).mp ((optimal h).mpr le_rfl))
  exact ⟨f.2, (covers_iff h).mpr f.1⟩

section Clipped

omit [Nonempty I] in
theorem clipped_iff (h : ∃ x, Feasible lo hi B x) :
    (Feasible lo hi B y ∧ Covers lo hi B y r) ↔
      Feasible (fun i => max (lower lo hi B i) (upper lo hi B i - r))
        (fun i => min (upper lo hi B i) (lower lo hi B i + r)) B y := by
  rw [covers_iff h]
  constructor
  · rintro ⟨hy,hc⟩
    exact ⟨fun i => ⟨max_le (tight hy i).1 (hc i).1, le_min (tight hy i).2 (hc i).2⟩,hy.2⟩
  intro hy
  have ha i := max_le_iff.mp (hy.1 i).1
  have hb i := le_min_iff.mp (hy.1 i).2
  exact ⟨⟨fun i => ⟨(le_max_left _ _).trans (ha i).1,
    (hb i).1.trans (min_le_left _ _)⟩,hy.2⟩, fun i => ⟨(ha i).2,(hb i).2⟩⟩

omit [Nonempty I] in
theorem clipped_lower (a b r : ℝ) : max a (b - r) = a + max 0 (b - a - r) := by
  by_cases h : b - a - r ≤ 0
  · rw [max_eq_left (show b-r ≤ a by linarith), max_eq_left h, add_zero]
  rw [max_eq_right (show a ≤ b-r by linarith), max_eq_right (le_of_not_ge h)]
  ring

omit [Nonempty I] in
theorem clipped_upper (a b r : ℝ) : min b (a + r) = b - max 0 (b - a - r) := by
  by_cases h : b - a - r ≤ 0
  · rw [min_eq_left (show b ≤ a+r by linarith), max_eq_left h, sub_zero]
  rw [min_eq_right (show a+r ≤ b by linarith), max_eq_right (le_of_not_ge h)]
  ring

def capacity (lo hi : I → ℝ) (B : ℝ) :=
  min (B - ∑ i, lower lo hi B i) ((∑ i, upper lo hi B i) - B)

omit [Nonempty I] in
theorem capacity_nonneg (h : ∃ x, Feasible lo hi B x) : 0 ≤ capacity lo hi B := by
  obtain ⟨x,hx⟩ := h
  exact le_min (sub_nonneg.mpr ((sum_le_sum fun i _ => (tight hx i).1).trans_eq hx.2))
    (sub_nonneg.mpr (hx.2.symm.trans_le (sum_le_sum fun i _ => (tight hx i).2)))

theorem nonneg_error (h : ∃ x, Feasible lo hi B x) (hr : independent lo hi B ≤ r) :
    0 ≤ r := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨y,hy⟩ := (independent_optimal h).mpr hr
  obtain ⟨x,hx⟩ := h
  exact (abs_nonneg _).trans (hy x hx i)

/-- A linear-time radius test once the coordinate intervals are known. -/
theorem capacity_test (h : ∃ x, Feasible lo hi B x) :
    (∃ y, Feasible lo hi B y ∧ Covers lo hi B y r) ↔ independent lo hi B ≤ r ∧
      (∑ i, max 0 (upper lo hi B i - lower lo hi B i - r)) ≤ capacity lo hi B := by
  rw [exists_congr (fun _ => clipped_iff h), feasible_iff]
  unfold fits
  refine and_congr ?_ ?_
  · constructor
    · exact fun g => half_le.mpr fun i => (le_max_right _ _).trans
        ((g i).trans (min_le_right _ _))
    intro hr i
    have hr' := nonneg_error h hr
    obtain ⟨x,hx⟩ := h
    have hw := (tight hx i).1.trans (tight hx i).2
    exact max_le (le_min hw (le_add_of_nonneg_right hr'))
      (le_min (sub_le_self _ hr') (half_le.mp hr i))
  simp only [fun i => clipped_lower (lower lo hi B i) (upper lo hi B i) r,
    fun i => clipped_upper (lower lo hi B i) (upper lo hi B i) r,
    sum_add_distrib, sum_sub_distrib, capacity, le_min_iff]
  exact and_congr (by constructor <;> intro g <;> linarith)
    (by constructor <;> intro g <;> linarith)

omit [Nonempty I] in
theorem positive_part (w : I → ℝ) (d : ℝ) :
    (∑ i, max 0 (w i)) ≤ d ↔ ∀ S : Finset I, (∑ i ∈ S, w i) ≤ d := by
  constructor
  · intro h S
    exact (sum_le_sum fun i _ => le_max_right 0 (w i)).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => le_max_left 0 (w i)).trans h)
  intro h
  have g := h (univ.filter fun i => 0 ≤ w i)
  simpa only [sum_filter, max_def] using g

/-- Optimal error when the output must obey the input intervals too.
The empty set contributes zero by real division, immaterial here. -/
def feasibleRadius (lo hi : I → ℝ) (B : ℝ) :=
  max (independent lo hi B) (univ.sup' univ_nonempty (fun S : Finset I =>
    ((∑ i ∈ S, (upper lo hi B i - lower lo hi B i)) - capacity lo hi B) / S.card))

theorem feasible_optimal (h : ∃ x, Feasible lo hi B x) :
    (∃ y, Feasible lo hi B y ∧ Covers lo hi B y r) ↔ feasibleRadius lo hi B ≤ r := by
  rw [capacity_test h, positive_part, feasibleRadius, max_le_iff, sup'_le_iff]
  refine and_congr_right fun hr => ?_
  simp only [mem_univ, forall_true_left]
  refine forall_congr' fun S => ?_
  rcases S.eq_empty_or_nonempty with e|e
  · subst S
    simp [capacity_nonneg h, nonneg_error h hr]
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr e
  rw [div_le_iff₀ hn, sum_sub_distrib, sum_const, nsmul_eq_mul]
  constructor <;> intro g <;> linarith

def feasibleCenter (lo hi : I → ℝ) (B : ℝ) :=
  fill (fun i => max (lower lo hi B i) (upper lo hi B i - feasibleRadius lo hi B))
    (fun i => min (upper lo hi B i) (lower lo hi B i + feasibleRadius lo hi B)) B

theorem feasibleCenter_ok (h : ∃ x, Feasible lo hi B x) :
    Feasible lo hi B (feasibleCenter lo hi B) ∧
      Covers lo hi B (feasibleCenter lo hi B) (feasibleRadius lo hi B) := by
  obtain ⟨y,hy⟩ := (feasible_optimal h).mpr le_rfl
  exact (clipped_iff h).mpr (fill_ok (feasible_iff.mp ⟨y,(clipped_iff h).mp hy⟩))

end Clipped

/-- Prefix of a descending width order, including the whole tie at j. -/
def widthPrefix (w : I → ℝ) (j : I) := univ.filter fun i => w j ≤ w i

omit [Nonempty I] in
theorem prefix_test (w : I → ℝ) (r d : ℝ) (hd : 0 ≤ d) :
    (∑ i, max 0 (w i - r)) ≤ d ↔
      ∀ j, (∑ i ∈ widthPrefix w j, (w i - r)) ≤ d := by
  constructor
  · exact fun h j => (positive_part _ _).mp h (widthPrefix w j)
  intro h
  let s := univ.filter fun i => r ≤ w i
  have hs : (∑ i, max 0 (w i - r)) = ∑ i ∈ s, (w i - r) := by
    simp only [s, sum_filter, max_def, sub_nonneg]
  rw [hs]
  rcases s.eq_empty_or_nonempty with he|he
  · simpa only [he, sum_empty] using hd
  obtain ⟨j,hj,hmin⟩ := exists_min_image s w he
  have e : s = widthPrefix w j := by
    ext i
    exact ⟨fun hi => mem_filter.mpr ⟨mem_univ _, hmin i hi⟩,
      fun hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans (mem_filter.mp hi).2⟩⟩
  rw [e]
  exact h j

def prefixRadius (lo hi : I → ℝ) (B : ℝ) :=
  let w := fun i => upper lo hi B i - lower lo hi B i
  max (independent lo hi B) (univ.sup' univ_nonempty (fun j =>
    ((∑ i ∈ widthPrefix w j, w i) - capacity lo hi B) / (widthPrefix w j).card))

/-- At most n nonempty prefixes suffice in place of 2^n subsets. -/
theorem prefix_exact (h : ∃ x, Feasible lo hi B x) :
    feasibleRadius lo hi B = prefixRadius lo hi B := by
  apply eq_of_forall_ge_iff
  intro r
  rw [← feasible_optimal h, capacity_test h, prefix_test _ _ _ (capacity_nonneg h)]
  unfold prefixRadius
  dsimp only
  rw [max_le_iff, sup'_le_iff]
  simp only [mem_univ, forall_true_left]
  refine and_congr Iff.rfl (forall_congr' fun j => ?_)
  let w := fun i => upper lo hi B i - lower lo hi B i
  have he : (widthPrefix w j).Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  have hn : 0 < ((widthPrefix w j).card : ℝ) := by exact_mod_cast card_pos.mpr he
  rw [div_le_iff₀ hn, sum_sub_distrib, sum_const, nsmul_eq_mul]
  constructor <;> intro g <;> linarith

/-- Five nonnegative contributions of total one. A sum-constrained output
requires a larger uniform error than five independently reported values. -/
theorem simplex_five :
    let a := fun _ : Fin 5 => (0 : ℝ)
    let b := fun _ : Fin 5 => (1 : ℝ)
    (∃ x, Feasible a b 1 x) ∧ independent a b 1 = 1/2 ∧
      radius a b 1 = 4/5 ∧ feasibleRadius a b 1 = 4/5 := by
  intro a b
  have h : ∃ x, Feasible a b 1 x := feasible_iff.mpr (by norm_num [fits, a, b])
  have h₁ : independent a b 1 = 1/2 := by
    norm_num [independent, upper, lower, a, b, sup'_const]
  have h₂ : radius a b 1 = 4/5 := by
    rw [radius,h₁]
    norm_num [upper, lower, a, b]
  refine ⟨h,h₁,h₂,le_antisymm ?_ ?_⟩
  · rw [← feasible_optimal h, capacity_test h, h₁]
    norm_num [capacity, upper, lower, a, b]
  rw [←h₂, ←optimal h]
  have f := feasibleCenter_ok h
  exact ⟨_,f.1.2,f.2⟩

/-- Fixing one of five components at zero makes all three radii
different. A sum-only optimizer can use the fixed component to absorb
imbalance, which is forbidden for a feasible optimizer. -/
theorem fixed_five :
    let a := fun _ : Fin 5 => (0 : ℝ)
    let b := fun i : Fin 5 => if i = 0 then (0 : ℝ) else 1
    (∃ x, Feasible a b 1 x) ∧ independent a b 1 = 1/2 ∧
      radius a b 1 = 3/5 ∧ feasibleRadius a b 1 = 3/4 := by
  intro a b
  have e₂ : (2 : Fin 5) ≠ 0 := by decide
  have e₃ : (3 : Fin 5) ≠ 0 := by decide
  have e₄ : (4 : Fin 5) ≠ 0 := by decide
  have hb : ∑ i, b i = 4 := by norm_num [b,Fin.sum_univ_five,e₂,e₃,e₄]
  have ha : ∑ i, a i = 0 := by simp [a]
  have h : ∃ x, Feasible a b 1 x := by
    apply feasible_iff.mpr
    exact ⟨fun i => by by_cases e : i = 0 <;> norm_num [a,b,e],
      by rw [ha]; norm_num,by rw [hb]; norm_num⟩
  have hl : lower a b 1 = a := by
    funext i
    rw [lower,hb]
    by_cases e : i = 0 <;> norm_num [a,b,e]
  have hu : upper a b 1 = b := by
    funext i
    rw [upper,ha]
    by_cases e : i = 0 <;> norm_num [a,b,e]
  have h₁ : independent a b 1 = 1/2 := by
    apply le_antisymm
    · rw [half_le,hl,hu]
      intro i
      by_cases e : i = 0 <;> norm_num [a,b,e]
    have hh := half_le.mp (le_refl (independent a b 1)) 1
    rw [hl,hu,show a 1 = 0 by rfl,show b 1 = 1 by rfl] at hh
    linarith
  have h₂ : radius a b 1 = 3/5 := by
    rw [radius,h₁,hl,hu,ha,hb]
    norm_num
  have hc : capacity a b 1 = 1 := by
    rw [capacity,hl,hu,ha,hb]
    norm_num
  have hp (r : ℝ) :
      (∑ i, max 0 (upper a b 1 i - lower a b 1 i - r)) = max 0 (-r) + 4*max 0 (1-r) := by
    rw [hl,hu]
    norm_num [Fin.sum_univ_five,a,b,e₂,e₃,e₄]
    ring
  refine ⟨h,h₁,h₂,le_antisymm ?_ ?_⟩
  · rw [← feasible_optimal h, capacity_test h, h₁, hp, hc]
    norm_num
  have g := ((capacity_test h).mp ((feasible_optimal h).mpr le_rfl)).2
  rw [hp,hc] at g
  generalize feasibleRadius a b 1 = r at g ⊢
  linarith only [g, le_max_left 0 (-r), le_max_right 0 (1-r)]

end Kasumi.Coupled.Recovery
#print axioms Kasumi.Coupled.Recovery.fill_ok
#print axioms Kasumi.Coupled.Recovery.feasible_iff
#print axioms Kasumi.Coupled.Recovery.tight
#print axioms Kasumi.Coupled.Recovery.updated
#print axioms Kasumi.Coupled.Recovery.coordinate
#print axioms Kasumi.Coupled.Recovery.unique_iff
#print axioms Kasumi.Coupled.Recovery.covers_iff
#print axioms Kasumi.Coupled.Recovery.balance_iff
#print axioms Kasumi.Coupled.Recovery.half_le
#print axioms Kasumi.Coupled.Recovery.independent_optimal
#print axioms Kasumi.Coupled.Recovery.optimal
#print axioms Kasumi.Coupled.Recovery.center_ok
#print axioms Kasumi.Coupled.Recovery.clipped_iff
#print axioms Kasumi.Coupled.Recovery.clipped_lower
#print axioms Kasumi.Coupled.Recovery.clipped_upper
#print axioms Kasumi.Coupled.Recovery.capacity_nonneg
#print axioms Kasumi.Coupled.Recovery.nonneg_error
#print axioms Kasumi.Coupled.Recovery.capacity_test
#print axioms Kasumi.Coupled.Recovery.positive_part
#print axioms Kasumi.Coupled.Recovery.feasible_optimal
#print axioms Kasumi.Coupled.Recovery.feasibleCenter_ok
#print axioms Kasumi.Coupled.Recovery.prefix_test
#print axioms Kasumi.Coupled.Recovery.prefix_exact
#print axioms Kasumi.Coupled.Recovery.simplex_five
#print axioms Kasumi.Coupled.Recovery.fixed_five
