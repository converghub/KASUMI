import SimplexNodal

/-! Nonvacuity of the integer tests for a complete P2 element, arbitrary
nodal velocity and all exterior rates free. The paired data on an
undirected edge are stored once per component. -/
noncomputable section
namespace Kasumi.Simplex
open Finset

variable {d : ℕ}

def flatCorner (i : Fin d) (f : Side (Fin d)) : DyadicCoord :=
  ⟨if f = some i then 1 else 0,0⟩

def flatEdge (i : Fin d) (f g : Side (Fin d)) : DyadicCoord :=
  ⟨if f = some i then if g = f then 0 else 1 else 0,1⟩

theorem flat_map (i : Fin d) : element flatCorner flatEdge i = coord i := by
  funext x
  have he (f g : Side (Fin d)) : readE flatEdge i f g * edgeShape f g x =
      if f = some i then 2*x i*bary g x - (if g = some i then 2*x i*x i else 0) else 0 := by
    by_cases hf : f = some i
    · subst f
      by_cases hg : g = some i
      · subst g; simp [readE,flatEdge,decode,bary,coord]
      · simp [readE,flatEdge,decode,hg,edgeShape,show bary (some i) x = x i by rfl]; ring
    · simp [readE,flatEdge,decode,hf]
  have hv (f : Side (Fin d)) : readV flatCorner i f * vertexShape f x =
      if f = some i then x i * (2*x i-1) else 0 := by
    by_cases hf : f = some i
    · subst f; simp [readV,flatCorner,decode,vertexShape,bary,coord]
    · simp [readV,flatCorner,decode,hf]
  unfold element nodalField nodal
  simp only [he,hv,← sum_ite_irrel,sum_const_zero,sum_sub_distrib,← mul_sum,bary_sum]
  simp [coord,bary,slack,← mul_sum]
  ring

theorem flat_jac (z : Side (Fin d)) (a i : Fin d) :
    jacInt flatCorner flatEdge 1 z a i = if a = i then 2 else 0 := by
  have he := dyadic_jac (v := @flatCorner d) (e := @flatEdge d) (k := 1)
    (fun _ _ => Nat.zero_le _) (fun _ _ _ => le_rfl) z a i
  rw [cornerJac,jac,flat_map,(hasD_coord _ _ _).der] at he
  by_cases h : a = i
  · rw [if_pos h]; exact_mod_cast (show (jacInt flatCorner flatEdge 1 z a i : ℝ) = 2 from
      by simpa [h] using he)
  · rw [if_neg h]; exact_mod_cast (show (jacInt flatCorner flatEdge 1 z a i : ℝ) = 0 from
      by simpa [h] using he)

theorem grouped_constant (k : ℤ) (w : Word (Fin d)) :
    grouped (fun _ => k) w = (d.factorial : ℤ)*k := by
  rw [grouped,sum_const,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul,multiplicity_exact,Fintype.card_fin]

def flatSamples (v : Vertices (Fin d) ℝ) (e : Edges (Fin d) ℝ) : Samples Unit d where
  mate := Equiv.refl _
  mobility := fun _ => 1
  link := fun _ => Equiv.refl _
  corner := fun _ => flatCorner
  edge := fun _ => flatEdge
  speed := fun _ => v
  midSpeed := fun _ => e
  exponent := fun _ => 1
  sign := fun _ => 1
  lowerBound := fun _ => (d.factorial : ℤ)*2^d
  upperBound := fun _ => (d.factorial : ℤ)*2^d

theorem flat_checked {M : Corners (Fin d) ℤ → Word (Fin d) → ℤ}
    (h : M (jacInt flatCorner flatEdge 1) = fun _ => 2^d)
    (v : Vertices (Fin d) ℝ) (e : Edges (Fin d) ℝ) : Checked (flatSamples v e) M := by
  refine ⟨⟨fun _ => rfl,fun _ => rfl,fun _ => zero_le_one,
    fun i => Reaches.outlet (i,none) zero_lt_one rfl⟩,
    fun _ _ _ => ?_,fun _ _ _ _ => le_rfl,fun _ => ⟨Or.inl rfl,?_,fun w _ => ?_⟩,
    fun _ h => (h rfl).elim,fun _ h => (h rfl).elim,fun _ h => (h rfl).elim,
    fun _ h => (h rfl).elim⟩
  · exact Nat.zero_le _
  · change 0 < (d.factorial : ℤ)*2^d
    exact mul_pos (by exact_mod_cast Nat.factorial_pos d) (by positivity)
  · simp only [cornerData,flatSamples,h,grouped_constant,one_mul,le_refl,and_self]

theorem checked_flat2 (v : Vertices Plane ℝ) (e : Edges Plane ℝ) :
    Checked (flatSamples v e) mixed2 := by
  apply flat_checked
  funext w
  norm_num [mixed2,flat_jac]

theorem checked_flat3 (v : Vertices Space ℝ) (e : Edges Space ℝ) :
    Checked (flatSamples v e) mixed3 := by
  apply flat_checked
  funext w
  norm_num [mixed3,flat_jac,show (1 : Space) ≠ 2 by decide,
    show (0 : Space) ≠ 2 by decide]

end Kasumi.Simplex

#print axioms Kasumi.Simplex.flat_map
#print axioms Kasumi.Simplex.flat_jac
#print axioms Kasumi.Simplex.grouped_constant
#print axioms Kasumi.Simplex.flat_checked
#print axioms Kasumi.Simplex.checked_flat2
#print axioms Kasumi.Simplex.checked_flat3
