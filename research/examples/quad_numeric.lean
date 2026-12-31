import quad_numeric_plan
import quad_numeric_angle

/-! Pointwise and shared precision for the two transcendental functions
in the bulk and sheet data. -/

namespace Kasumi.Quadrature.Numeric

/-- Least precision making the dyadic contribution w / 2^j at most t. -/
def bitCount (w t : ℚ) := halves ⌈w/t⌉₊

/-- Requiring a strict tolerance affects powers of two. -/
def strictBitCount (w t : ℚ) := halves (⌊w/t⌋₊ + 1)

theorem bitCount_iff {w t : ℚ} (ht : 0 < t) (j : ℕ) :
    bitCount w t ≤ j ↔ w / 2^j ≤ t := by
  rw [bitCount,halves_iff,Nat.ceil_le,div_le_iff₀ ht,div_le_iff₀ (by positivity)]
  push_cast
  rw [mul_comm]

theorem strictBitCount_iff {w t : ℚ} (hw : 0 ≤ w) (ht : 0 < t) (j : ℕ) :
    strictBitCount w t ≤ j ↔ w / 2^j < t := by
  rw [strictBitCount,halves_iff,Nat.succ_le_iff,Nat.floor_lt (div_nonneg hw ht.le),
    div_lt_iff₀ ht,div_lt_iff₀ (by positivity)]
  push_cast
  rw [mul_comm]

theorem pointwise (r : ℚ) {t : ℚ} (ht : 0 < t) :
    |Real.exp r - exponential r (bitCount 1 t)| ≤ (t:ℝ) ∧
    |Real.arctan r - angle r (bitCount 1 t)| ≤ (t:ℝ) := by
  have h := (Rat.cast_le (K:=ℝ)).mpr ((bitCount_iff ht (bitCount 1 t)).mp le_rfl)
  push_cast at h
  exact ⟨(exponential_spec r _).trans h,(angle_spec r _).trans h⟩

theorem strict_pointwise (r : ℚ) {t : ℚ} (ht : 0 < t) :
    |Real.exp r - exponential r (strictBitCount 1 t)| < (t:ℝ) ∧
    |Real.arctan r - angle r (strictBitCount 1 t)| < (t:ℝ) := by
  have h := (Rat.cast_lt (K:=ℝ)).mpr
    ((strictBitCount_iff zero_le_one ht (strictBitCount 1 t)).mp le_rfl)
  push_cast at h
  exact ⟨(exponential_spec r _).trans_lt h,(angle_spec r _).trans_lt h⟩

/-- Precomputation shared by any finite grid. Only the exponential needs
an argument interval. The reference angle works for every rational input. -/
structure Plan where
  depth : ℕ
  upper : ℕ
  count : ℕ
  constant : ℚ
  bits : ℕ

def prepare (l u : ℚ) (j : ℕ) : Plan :=
  let s := halves ⌈max (-l) u⌉₊
  let b := ⌈u⌉₊
  let p := winner (work j s b)
  ⟨s+p.2,b,p.1,reference j,j⟩

def gridExp (p : Plan) (r : ℚ) := batchExp p.depth p.upper p.count r p.bits

def gridAngle (p : Plan) (r : ℚ) := intervalAngle p.constant r p.bits

theorem grid_exp_spec (j : ℕ) {l u r : ℚ} (hl : l ≤ r) (hu : r ≤ u) :
    |Real.exp r - gridExp (prepare l u j) r| ≤ 1 / (2:ℝ)^j := by
  let a := max (-l) u
  have h₁ : |r| ≤ a := abs_le.mpr
    ⟨(neg_le.mpr (le_max_left (-l) u)).trans hl, hu.trans (le_max_right _ _)⟩
  have h₂ : a ≤ (2:ℚ)^halves ⌈a⌉₊ := by
    refine (Nat.le_ceil a).trans ?_
    exact_mod_cast (halves_iff _ _).mp (le_refl (halves ⌈a⌉₊))
  let s := halves ⌈a⌉₊
  let b := ⌈u⌉₊
  let d := work j s b
  let p := winner d
  change |Real.exp r - batchExp (s+p.2) b p.1 r j| ≤ _
  have e : p.1 = degree (work j (s+p.2) b) p.2 := by
    rw [show work j (s+p.2) b = d+p.2 by unfold d work; omega]
    exact winner_degree d
  rw [e]
  exact batch_spec j p.2 (h₁.trans h₂) (hu.trans (Nat.le_ceil u))

theorem grid_angle_spec (j : ℕ) (l u r : ℚ) :
    |Real.arctan r - gridAngle (prepare l u j) r| ≤ 1 / (2:ℝ)^j :=
  intervalAngle_spec _ (reference_spec j)

def OnMesh (d : ℕ) (r : ℚ) : Prop := ∃ z : ℤ, r = unpack d z

theorem mesh_zero (d : ℕ) : OnMesh d 0 := ⟨0,(unpack_zero d).symm⟩

theorem mesh_one (d : ℕ) : OnMesh d 1 := by
  refine ⟨2^d,?_⟩
  unfold unpack
  push_cast
  exact (div_self (by positivity : (2:ℚ)^d ≠ 0)).symm

theorem mesh_down (d : ℕ) (r : ℚ) : OnMesh d (down d r) := ⟨⌊r*2^d⌋,rfl⟩

theorem mesh_neg {d : ℕ} {r : ℚ} (h : OnMesh d r) : OnMesh d (-r) := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨-z,by rw [unpack,unpack,Int.cast_neg,neg_div]⟩

theorem mesh_interval_exp (s b : ℕ) (r : ℚ) (j : ℕ) :
    OnMesh (j+1) (intervalExp s b r j) := by
  rw [interval_eq]
  exact mesh_down _ _

theorem mesh_interval_angle (c r : ℚ) (j : ℕ) :
    OnMesh (j+1) (intervalAngle c r j) := by
  unfold intervalAngle
  split
  · exact mesh_down _ _
  · exact mesh_neg (mesh_down _ _)

theorem mesh_exp (r : ℚ) (j : ℕ) : OnMesh (j+1) (exponential r j) := by
  unfold exponential
  split
  · exact mesh_one _
  split
  · exact mesh_zero _
  exact mesh_interval_exp _ _ _ _

theorem mesh_angle (r : ℚ) (j : ℕ) : OnMesh (j+1) (angle r j) := by
  unfold angle
  split
  · exact mesh_zero _
  exact mesh_interval_angle _ _ _

/-- Nonnegative arguments give a lower endpoint without subtracting
the absolute radius. -/
theorem positive_direction {r : ℚ} (hr : 0 ≤ r) (j : ℕ) :
    1 ≤ exponential r j ∧ (exponential r j:ℝ) ≤ Real.exp r := by
  unfold exponential
  split
  · rename_i he
    rw [he, Rat.cast_zero, Real.exp_zero, Rat.cast_one]
    exact ⟨le_rfl,le_rfl⟩
  rename_i hn
  have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hn)
  rw [if_neg (show ¬r ≤ -(j:ℚ) from by linarith),interval_eq,signedExp,if_pos hr]
  obtain ⟨ho,hu,_⟩ := rising_spec (work j (halves ⌈|r|⌉₊) ⌈r⌉₊)
    0 (halves ⌈|r|⌉₊) hr (by rw [pow_zero,mul_one]; exact (le_abs_self _).trans (halves_cap r))
  exact ⟨down_one _ ho, (down_le _ _).trans hu⟩

theorem exponential_nonnegative (r : ℚ) (j : ℕ) : 0 ≤ exponential r j := by
  rcases le_or_gt 0 r with h|h
  · exact zero_le_one.trans (positive_direction h _).1
  unfold exponential
  rw [if_neg h.ne]
  split
  · exact le_rfl
  rw [interval_eq,signedExp,if_neg (not_le.mpr h)]
  have hv := (rising_spec (work j (halves ⌈|r|⌉₊) ⌈r⌉₊)
    0 (halves ⌈|r|⌉₊) (neg_nonneg.mpr h.le)
    (by rw [pow_zero,mul_one]; exact (neg_le_abs r).trans (halves_cap r))).1
  have hu := zero_le_one.trans hv
  rw [down]
  positivity

/-- All counts satisfying the stated sufficient tail test are allowed.
The lower limit is the initial dyadic reduction determined by the interval. -/
theorem grid_cost_iff (l u : ℚ) (j z : ℕ) :
    let s := halves ⌈max (-l) u⌉₊
    let b := ⌈u⌉₊
    let p := prepare l u j
    p.depth + p.count ≤ z ↔
      ∃ m n : ℕ, s ≤ m ∧ 0 < n ∧ sufficient (work j m b) (m-s) n ∧ m+n ≤ z := by
  intro s b p
  let d := work j s b
  let v := winner d
  change s+v.2+v.1 ≤ z ↔ _
  obtain ⟨⟨hp,hv⟩,hmin⟩ := winner_spec d
  constructor
  · intro h
    refine ⟨s+v.2,v.1,by omega,hp,?_,h⟩
    rw [show s+v.2-s = v.2 by omega,
      show work j (s+v.2) b = d+v.2 by unfold d work; omega]
    exact hv
  · rintro ⟨m,n,hm,hn,h,he⟩
    rw [show work j m b = d+(m-s) by unfold d work; omega] at h
    have ho : stages v ≤ n+(m-s) :=
      (winner_iff d (n+(m-s))).mpr ⟨n,_,hn,h,le_rfl⟩
    unfold stages at ho
    omega

/-- At 55 base bits the minimum is fourteen stages after the initial
halvings. The tie break selects three extra squarings. -/
theorem winner_example : winner 55 = (11,3) := by
  have he : ∀ n t : Fin 15, 0 < n.val →
      (n.val+t.val < 14 ∨ n.val+t.val = 14 ∧ t.val ≤ 3) →
      ((n.val+1)*2^(55+t.val) ≤ 2^(t.val*n.val)*(n.val.factorial*n.val)) →
      n.val = 11 ∧ t.val = 3 := by decide +kernel
  obtain ⟨⟨hp,hv⟩,hmin⟩ := winner_spec 55
  have hc := hmin 11 3 (by decide) (by unfold sufficient; decide +kernel)
  dsimp [dominates,stages] at hc
  have h := he ⟨(winner 55).1,by omega⟩ ⟨(winner 55).2,by omega⟩ hp hc hv
  exact Prod.ext h.1 h.2

theorem grid_example :
    (prepare (-12) 12 24).depth = 7 ∧ (prepare (-12) 12 24).count = 11 ∧
    degree (work 24 4 12) 0 = 19 := by
  have hx : halves 12 = 4 := by
    have hl := (halves_iff 12 4).mpr (by decide)
    have hu : ¬halves 12 ≤ 3 := mt (halves_iff 12 3).mp (by decide)
    omega
  have hb : ⌈(12:ℚ)⌉₊ = 12 := by decide +kernel
  have hc : ⌈max (-( -12:ℚ)) 12⌉₊ = 12 := by decide +kernel
  simp only [prepare,hc,hx,hb,show work 24 4 12 = 55 by rfl,winner_example]
  decide +kernel

end Kasumi.Quadrature.Numeric

#print axioms Kasumi.Quadrature.Numeric.bitCount_iff
#print axioms Kasumi.Quadrature.Numeric.strictBitCount_iff
#print axioms Kasumi.Quadrature.Numeric.pointwise
#print axioms Kasumi.Quadrature.Numeric.strict_pointwise
#print axioms Kasumi.Quadrature.Numeric.grid_exp_spec
#print axioms Kasumi.Quadrature.Numeric.grid_angle_spec
#print axioms Kasumi.Quadrature.Numeric.mesh_zero
#print axioms Kasumi.Quadrature.Numeric.mesh_one
#print axioms Kasumi.Quadrature.Numeric.mesh_down
#print axioms Kasumi.Quadrature.Numeric.mesh_neg
#print axioms Kasumi.Quadrature.Numeric.mesh_interval_exp
#print axioms Kasumi.Quadrature.Numeric.mesh_interval_angle
#print axioms Kasumi.Quadrature.Numeric.mesh_exp
#print axioms Kasumi.Quadrature.Numeric.mesh_angle
#print axioms Kasumi.Quadrature.Numeric.positive_direction
#print axioms Kasumi.Quadrature.Numeric.exponential_nonnegative
#print axioms Kasumi.Quadrature.Numeric.grid_cost_iff
#print axioms Kasumi.Quadrature.Numeric.winner_example
#print axioms Kasumi.Quadrature.Numeric.grid_example
