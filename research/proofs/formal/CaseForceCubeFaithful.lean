import CaseForceCubePair

/-! Faithful subtraction may select either enclosing binary64 number, even
at the four non-midpoint inexact rows. Certify both neighbors, count all
admissible fields and bound their deviations from the archived lift. -/
noncomputable section
namespace Kasumi.CaseForce.Cube
open Kasumi.CaseForce.Binary64 Kasumi.PressureWork

theorem finite_neg {x : ℝ} (h : FiniteValue x) : FiniteValue (-x) := by
  obtain ⟨m,e,hm,hl,hu,he⟩ := h
  exact ⟨-m,e,by rwa [abs_neg],hl,hu,by rw [he,Int.cast_neg,neg_mul]⟩

theorem up_grid {x y : ℝ} {n : ℕ} (hy : FiniteValue y)
    (aligned : ∃ m : ℤ, y * 2^n = m)
    (safe : (2:ℝ)^52 + |x-y| * 2^n ≤ |x| * 2^n)
    (above : x ≤ y) (close : (y-x) * 2^n < 1) : Up x y := by
  obtain ⟨m,hm⟩ := aligned
  have hd : Down (-x) (-y) := by
    apply down_grid (n:=n) (finite_neg hy) _ _ (neg_le_neg above)
    · rwa [neg_sub_neg]
    · exact ⟨-m,by rw [neg_mul,hm,Int.cast_neg]⟩
    · rwa [neg_sub_neg,abs_sub_comm,abs_neg]
  exact ⟨hy,above,fun z hz hxz => neg_le_neg_iff.mp
    (hd.2.2 _ (finite_neg hz) (neg_le_neg hxz))⟩

theorem lower_nearest {x y : ℝ} (hy : Nearest x y) (h : y ≤ x) : Down x y := by
  refine ⟨hy.1,h,fun z hz hzx => ?_⟩
  have hh := hy.2 z hz
  rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr hzx)] at hh
  linarith only [hh]

theorem nearest_faithful {x y : ℝ} (h : Nearest x y) : Faithful x y := by
  rcases le_total y x with ha | ha
  · exact .inl (lower_nearest h ha)
  exact .inr (upper_nearest h ha)

def testNeighbor (r : Row) : Bool :=
  let t := r.alt
  let gap := |r.x - t.units| * 2^t.n
  fits t && decide (2^52 * scale + gap ≤ |r.x| * 2^t.n ∧ gap < scale ∧
    ((r.lift.units < r.x ∧ r.x < t.units) ∨ (t.units < r.x ∧ r.x < r.lift.units)))

theorem neighbors_checked : inexactRows.all (fun e => testNeighbor (rows e)) = true := by
  decide +kernel

theorem nearby {r : Row} (h : testNeighbor r = true)
    (hn : Nearest (decode r.x) (decode r.lift.units)) :
    decode r.lift.units ≠ decode r.alt.units ∧
    ∀ z, Faithful (decode r.x) z ↔ z = decode r.lift.units ∨ z = decode r.alt.units := by
  simp only [testNeighbor,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨ht,hs,hg,ho⟩ := h
  have aligned : ∃ m : ℤ, decode r.alt.units * 2^r.alt.n = m := ⟨_,grid_word ht⟩
  have close : |decode r.x - decode r.alt.units| * 2^r.alt.n < 1 := by
    rw [←decode_sub,decode,abs_div,abs_of_pos scale_pos,div_mul_eq_mul_div,div_lt_one scale_pos]
    exact_mod_cast hg
  rcases ho with ⟨hl,hu⟩ | ⟨hl,hu⟩
  · have below := decode_order hl
    have above := decode_order hu
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr above)] at close
    exact ⟨(below.trans above).ne,fun _ => faithful_cases (lower_nearest hn below.le)
      (up_grid (finite_word ht) aligned (grid_safe hs) above.le close)⟩
  · have below := decode_order hl
    have above := decode_order hu
    rw [abs_of_pos (sub_pos.mpr below)] at close
    refine ⟨(below.trans above).ne',fun _ => ?_⟩
    exact (faithful_cases (down_grid (finite_word ht) aligned (grid_safe hs) below.le close)
      (upper_nearest hn above.le)).trans or_comm

theorem inexact_choices (e : Edge) (h : e ∈ inexactRows) :
    field 0 e ≠ decode (rows e).alt.units ∧
    ∀ z, Faithful (input e) z ↔ z = field 0 e ∨ z = decode (rows e).alt.units := by
  rw [input_eq,even_eq]
  exact nearby (List.all_eq_true.mp neighbors_checked _ h) (words e).1.toEven.1

theorem exact_choice (e : Edge) (h : e ∉ inexactRows) (z : ℝ) :
    Faithful (input e) z ↔ z = field 0 e := by
  have he := not_not.mp (mt (face_census e).2.2.1.mp h)
  rw [faithful_cases (lower_nearest (to_even e).1 he.le)
    (upper_nearest (to_even e).1 he.ge),or_self]

def FaithfulField (u : Vec Edge) := ∀ e, Faithful (input e) (u e)

theorem rounded_faithful {u : Vec Edge} (h : Rounded u) : FaithfulField u :=
  fun e => nearest_faithful (h e)

theorem count_row (e : Edge) :
    Nat.card {z : ℝ // Faithful (input e) z} = if e ∈ inexactRows then 2 else 1 := by
  change Nat.card (↑{z : ℝ | Faithful (input e) z}) = _
  rw [Set.Nat.card_coe_set_eq]
  split_ifs with h
  · obtain ⟨hn,hc⟩ := inexact_choices e h
    apply Set.ncard_eq_two.mpr
    exact ⟨_,_,hn,Set.ext fun z => hc z⟩
  · have he : {z : ℝ | Faithful (input e) z} = {field 0 e} := Set.ext fun z => exact_choice e h z
    rw [he,Set.ncard_singleton]

theorem count_faithful : Nat.card {u : Vec Edge // FaithfulField u} = 2048 := by
  have e : {u : Vec Edge // FaithfulField u} ≃ ((j : Edge) → {z : ℝ // Faithful (input j) z}) :=
    Equiv.subtypePiEquivPi (p:=fun j z => Faithful (input j) z)
  have h : Finset.univ.filter (fun j => j ∈ inexactRows) = inexactRows.toFinset := by
    ext i
    simp
  rw [Nat.card_congr e,Nat.card_pi]
  simp_rw [count_row]
  rw [←Finset.prod_filter _ (fun _ => 2),Finset.prod_const,h,
    List.toFinset_card_of_nodup (by decide +kernel : inexactRows.Nodup)]
  decide +kernel

def width (e : Edge) : ℤ :=
  if e ∈ inexactRows then |(rows e).alt.units - (rows e).lift.units| else 0

theorem width_bound {u : Vec Edge} (hu : FaithfulField u) (e : Edge) :
    |u e - field 0 e| ≤ decode (width e) := by
  rw [width]
  split_ifs with h
  · rcases ((inexact_choices e h).2 _).mp (hu e) with h₀ | h₁
    · rw [h₀,sub_self,abs_zero,decode,Int.cast_abs]
      exact div_nonneg (abs_nonneg _) scale_pos.le
    · rw [h₁,even_eq,←decode_sub,decode,decode,abs_div,abs_of_pos scale_pos,Int.cast_abs]
  · rw [(exact_choice e h _).mp (hu e),sub_self,abs_zero,decode,Int.cast_zero,zero_div]

end Kasumi.CaseForce.Cube

#print axioms Kasumi.CaseForce.Cube.finite_neg
#print axioms Kasumi.CaseForce.Cube.up_grid
#print axioms Kasumi.CaseForce.Cube.lower_nearest
#print axioms Kasumi.CaseForce.Cube.nearest_faithful
#print axioms Kasumi.CaseForce.Cube.neighbors_checked
#print axioms Kasumi.CaseForce.Cube.nearby
#print axioms Kasumi.CaseForce.Cube.inexact_choices
#print axioms Kasumi.CaseForce.Cube.exact_choice
#print axioms Kasumi.CaseForce.Cube.rounded_faithful
#print axioms Kasumi.CaseForce.Cube.count_row
#print axioms Kasumi.CaseForce.Cube.count_faithful
#print axioms Kasumi.CaseForce.Cube.width_bound
