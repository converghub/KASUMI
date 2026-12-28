import PeriodicSeam
import SmoothSharper
import Levels

/-! On the physical grid only the sampling windows are periodic.
The term from the internal section is estimated as a line source. -/
noncomputable section
namespace Kasumi.Grid
open OrderLaw.Oracle Finset Smooth
variable {m d a : ℕ}

private theorem cost_pos (j : ℕ) : 0 < cost j := by
  have : 0 < (2:ℕ)^j := by positivity
  exact pow_pos (by omega : 0 < 2*2^j-1) _

theorem cost_sum (d : ℕ) : 3*(∑ j ∈ range d, cost j) + 4 ≤ 4 * 2^(2*d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,Nat.mul_succ,pow_add]
    linarith only [ih,cost_bound d]

theorem half_card (m : ℕ) : Fintype.card (HalfSite m) = 2*m*m := by
  simp [HalfSite]

private theorem bounded_energy (h : HalfSite m → ℝ) (hh : ∀ i, |h i| ≤ 1) :
    energy h ≤ 2*(m:ℝ)*m := by
  have hp : (∑ i, (h i)^2) ≤ ∑ _ : HalfSite m, (1:ℝ) := by
    refine sum_le_sum fun i _ => ?_
    simpa using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hh i)
  rw [sum_const,card_univ,half_card,nsmul_eq_mul,mul_one] at hp
  push_cast at hp
  exact hp

private theorem box_linear {I V : Type} (P : Equiv.Perm I) (s : ℕ)
    (f : I → (V → ℝ) → ℝ) (h : ∀ i, LinearRule (f i)) (i : I) :
    LinearRule (fun r => box P s (fun t => f t r) i) := by
  let g := fun j => f ((P : I → I)^[j] i)
  have hs := (LinearRule.sum (f := g) (range s) (fun _ => h _)).mul (s:ℝ)⁻¹
  simpa only [box,g,div_eq_inv_mul] using hs

private theorem tent_linear {I V : Type} (P Q : Equiv.Perm I) (s : ℕ)
    (site : I → V) (i : I) :
    LinearRule (fun r => tent P Q s (fun t => r (site t)) i) := by
  let f : I → (V → ℝ) → ℝ := fun t r => r (site t)
  let op := fun (X : Equiv.Perm I) (a : I → (V → ℝ) → ℝ) i r => box X s (fun t => a t r) i
  have h0 := fun i => LinearRule.coordinate (site i)
  have h1 := box_linear Q s f h0
  have h2 := box_linear Q s (op Q f) h1
  have h3 := box_linear P s (op Q (op Q f)) h2
  exact box_linear P s (op P (op Q (op Q f))) h3 i

theorem multiscale_experiment (hm : 0 < m) (hw : 2^d ≤ m) (ha : 0 < a)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : 1/x+1/y ≤ 1)
    {R : ℝ} (hb : 16*(m:ℝ)^2 * (9*x*(m:ℝ)^2 + y*((2:ℝ)^d-1)*m) ≤ R*a) :
    Unbiased (unitGrid (2*m) (2*m)) (d*a + ∑ j ∈ range d, cost j)
      (fun r => d*total (slab (2*m) (2*m) m) r) (fun _ => R) := by
  obtain ⟨site,P,Q,hPQ,sumSite,liftR⟩ := periodic_seam m hm
  let f := fun (j : ℕ) i (r : Cell (2*m) (2*m) → ℝ) =>
    tent P Q (2^j) (fun t => r (site t)) i
  have hI : Nonempty (HalfSite m) := ⟨⟨⟨0,by omega⟩,⟨0,hm⟩⟩⟩
  refine levels_experiment (d:=d) ha cost cost_pos f ?_ (fun _ _ => tent_linear P Q _ site _) ?_ ?_
  · intro j i
    obtain ⟨S,hS,hdep⟩ := tent_support_cost P Q j i
    apply reads_on (card_image_le (f := site) |>.trans hS)
    exact fun r u h => hdep _ _ (fun v hv => h (site v) (mem_image_of_mem _ hv))
  · intro j r
    unfold f
    rw [tent_total P Q (by positivity),sumSite]
  intro r hr
  obtain ⟨h,v,z,hrep,hh,hv,hz⟩ := liftR r hr
  have ht := dyadic_seam_cost P Q hPQ h v z (fun i => r (site i)) hrep hw hz hx hy hxy
  have bound := mul_le_mul_of_nonneg_left
    (add_le_add (bounded_energy h hh) (bounded_energy v hv))
    (show 0 ≤ x * (9/2) by positivity)
  unfold f
  rw [half_card]
  push_cast
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left bound (sq_nonneg (m:ℝ)),hb]

theorem multiscale (hm : 0 < m) (hd : 0 < d) (hw : 2^d ≤ m) (ha : 0 < a)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : 1/x+1/y ≤ 1)
    (hb : 12 * (9*x*(m:ℝ)^2 + y*((2:ℝ)^d-1)*m) ≤ (d:ℝ)^2*a) :
    LinearCan (unitGrid (2*m) (2*m)) (slab (2*m) (2*m) m)
      (d*a + ∑ j ∈ range d, cost j) m := by
  have hu := multiscale_experiment hm hw ha hx hy hxy (R:=4*(m:ℝ)^2*d^2/3)
    (by linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (m:ℝ))])
  apply (hu.scale (3/(4*d))).absolute (Nat.cast_pos.mpr hm)
  intro r hr
  have hf : |total (slab (2*m) (2*m) m) r| ≤ 2*(m:ℝ) := by
    obtain ⟨⟨g,hg,rfl⟩,_⟩ := hr
    refine (cut_bound hg _).trans ?_
    rw [unitGrid,slab_cut zero_le_one zero_le_one hm (by omega),mul_one]
    push_cast
    exact le_rfl
  exact shrink_half (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hd) hf (by linarith)

/-- A convenient integer specialization. -/
theorem levels_120 (hm : 0 < m) (hd : 0 < d) (hw : 38*2^d ≤ m)
    (hb : 120*m^2 ≤ d^2*a) :
    LinearCan (unitGrid (2*m) (2*m)) (slab (2*m) (2*m) m)
      (d*a + ∑ j ∈ range d, cost j) m := by
  have ha : 0 < a := by
    by_contra! he
    have hz := Nat.eq_zero_of_le_zero he
    rw [hz,mul_zero] at hb
    exact not_lt_of_ge hb (by positivity)
  refine multiscale hm hd (by omega) ha (x := 19/18) (y := 19)
    (by norm_num) (by norm_num) (by norm_num) ?_
  have hw' : 38*(2:ℝ)^d ≤ m := by exact_mod_cast hw
  have hb' : 120*(m:ℝ)^2 ≤ (d:ℝ)^2*a := by exact_mod_cast hb
  have hu := mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg (α := ℝ) m)
  linarith only [hu,hb',Nat.cast_nonneg (α := ℝ) m]

end Kasumi.Grid
#print axioms Kasumi.Grid.multiscale
#print axioms Kasumi.Grid.levels_120
