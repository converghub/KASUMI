import ImpactBoundaryRecover

/-! Affine reconstruction and componentwise sensitivity to sensor noise.
The four input coordinates are the two exterior samples, the seam
sample and the total reading. Only the first two are divided by the
contrast. The solid estimate is insensitive to seam measurement error. -/
noncomputable section
namespace Kasumi.Impact.Boundary
open Coupled Film Set

def report (P : Samples) (R : ℝ) : Fin 4 → ℝ := ![P.first,P.second,P.seam,R]

variable (d : Setup) {S : Stack} (w : Window S)

def gains (N : ℕ) : Fin 8 → Fin 4 → ℝ :=
  let D := resistance w 1 / contrast w
  let H := 4 * massTime w
  let V := H / contrast w
  let T := timeError w 1 N / contrast w
  let I := stopError w 1 N / contrast w
  let C := V - D - T - I
  ![0,![D,-D,0,0],![H-V,V,-H,0],![C-H,-C,0,1],![0,0,H,0],0,![T,-T,0,0],![I,-I,0,0]]

def offset (A B f g : ℝ) : Fin 8 → ℝ :=
  let a := events w
  let b := spaceError S A B f g
  ![a,0,0,-a-b,0,b,0,0]

def decode (A B f g : ℝ) (N : ℕ) (y : Fin 4 → ℝ) (j : Fin 8) :=
  offset w A B f g j + ∑ k, gains w N j k * y k

theorem linear_recovery (P : Samples) (R A B f g : ℝ) (N : ℕ)
    (hk : 0 ≤ inferredSquare w P) :
    decode w A B f g N (report P R) = recover w P R A B f g N := by
  let u := Real.sqrt (inferredSquare w P)
  have hd : resistance w u = resistance w 1 * inferredSquare w P := by
    simp only [resistance,kinetic,u,Real.sq_sqrt hk]
    ring
  have ht : timeError w u N = timeError w 1 N * inferredSquare w P := by
    simp only [timeError,beEnergy,kinetic,u,Real.sq_sqrt hk]
    ring
  have hs : stopError w u N = stopError w 1 N * inferredSquare w P := by
    simp only [stopError,stoppedEnergy,kinetic,u,Real.sq_sqrt hk]
    ring
  unfold u at hd ht hs
  simp only [recover,hd,ht,hs]
  funext j
  fin_cases j <;> simp [decode,Fin.sum_univ_four,offset,gains,report,inferredRate,inferredSquare] <;>
    ring

theorem exact_decode (b i : Bool) {A B f g : ℝ} {N : ℕ} (h : S.Oriented) (hn : 0 < N)
    (ha : A ∈ Icc 0 (Hybrid.initialSpace w)) (hb : B ∈ Icc 0 (Hybrid.finalSpace w))
    (hf : f ∈ Icc (0:ℝ) 1) (hg : g ∈ Icc (0:ℝ) 1) :
    decode w A B f g N (report (samples d w b i) (Hybrid.reading d w A B f g N)) =
      Hybrid.channels d w A B f g N := by
  rw [linear_recovery _ _ _ _ _ _ _ _ (by rw [infer_square]; exact sq_nonneg _),
    recover_channels d w h hn ha hb hf hg]

theorem sensitivity (A B f g : ℝ) (N : ℕ) (y η : Fin 4 → ℝ) (j : Fin 8) :
    decode w A B f g N (y+η) j - decode w A B f g N y j =
      ∑ k, gains w N j k * η k := by
  simp only [decode,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring

def tolerance (N : ℕ) (ε : Fin 4 → ℝ) (j : Fin 8) := ∑ k, |gains w N j k| * ε k

theorem noise_bound (A B f g : ℝ) (N : ℕ) (y : Fin 4 → ℝ) (j : Fin 8)
    {ε η : Fin 4 → ℝ} (hm : ∀ k, |η k| ≤ ε k) :
    |decode w A B f g N (y+η) j - decode w A B f g N y j| ≤ tolerance w N ε j := by
  rw [sensitivity,tolerance]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hm k) (abs_nonneg _)

/-- Sharp for independent additive errors in the four reported values.
The perturbed report need not itself be a physical solution. -/
theorem noise_sharp (A B f g : ℝ) (N : ℕ) (y : Fin 4 → ℝ) (j : Fin 8)
    {ε : Fin 4 → ℝ} (he : ∀ k, 0 ≤ ε k) :
    IsGreatest {v | ∃ η : Fin 4 → ℝ, (∀ k, |η k| ≤ ε k) ∧
      |decode w A B f g N (y+η) j - decode w A B f g N y j| = v} (tolerance w N ε j) := by
  let η := fun k => if 0 ≤ gains w N j k then ε k else -ε k
  have hm (k : Fin 4) : |η k| ≤ ε k := by
    unfold η
    split <;> simp [abs_of_nonneg (he k)]
  have hp : 0 ≤ tolerance w N ε j :=
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (he k)
  refine ⟨⟨η,hm,?_⟩,?_⟩
  · rw [sensitivity,←abs_of_nonneg hp]
    apply congrArg abs
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold η
    split
    · rw [abs_of_nonneg (by assumption)]
    rename_i hn
    rw [abs_of_nonpos (le_of_not_ge hn),neg_mul,mul_neg]
  rintro _ ⟨ξ,hξ,rfl⟩
  exact noise_bound w A B f g N y j hξ

end Kasumi.Impact.Boundary
#print axioms Kasumi.Impact.Boundary.linear_recovery
#print axioms Kasumi.Impact.Boundary.exact_decode
#print axioms Kasumi.Impact.Boundary.sensitivity
#print axioms Kasumi.Impact.Boundary.noise_bound
#print axioms Kasumi.Impact.Boundary.noise_sharp
