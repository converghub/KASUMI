import CaseForceWeakCubic

/-! P2 interpolation and the derivative along the RT0 basis. -/
noncomputable section
namespace Kasumi.CaseForce.Patch

def coord (x y : ℝ) (i : Fin 3) : ℝ := bary i x y

def vertex (r i : Fin 3) : ℝ := if i=r then 1 else 0

theorem vertex_coord (r : Fin 3) :
    coord (vertex r 1) (vertex r 2) = vertex r := by
  ext i
  fin_cases i <;> fin_cases r <;> simp +decide [vertex,coord,bary]

theorem bary_ray (r : Fin 3) (x y s : ℝ) :
    coord (x+s*(x-vertex r 1)) (y+s*(y-vertex r 2)) =
      fun i => coord x y i + s*(coord x y i - vertex r i) := by
  ext i
  fin_cases i <;> fin_cases r <;> simp +decide [vertex,coord,bary] <;> ring

theorem node_symm (t : Tri) (i j : Fin 3) : node t i j = node t j i := by
  fin_cases i <;> fin_cases j <;> rfl

variable (f : Node → ℤ) (t : Tri)

theorem net_symm (i j : Fin 3) : net f t i j = net f t j i := by
  by_cases h : i=j
  · rw [h]
  · rw [net,net,if_neg h,if_neg (Ne.symm h),node_symm t i j]
    ring

/-- Bilinear form with the symmetric matrix of doubled Bernstein controls. -/
def pol (v w : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, (net f t i j:ℝ) * v i * w j

def p2 (v : Fin 3 → ℝ) : ℝ := pol f t v v / 2

theorem pol_symm (v w : Fin 3 → ℝ) : pol f t v w = pol f t w v := by
  unfold pol
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [net_symm f t j i]
  ring

theorem pol_sub (v w z : Fin 3 → ℝ) :
    pol f t (v-w) z = pol f t v z - pol f t w z := by
  simp only [pol,Pi.sub_apply,mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem row (r : Fin 3) (v : Fin 3 → ℝ) :
    pol f t (vertex r) v = ∑ k, (net f t r k:ℝ) * v k := by
  unfold pol
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [vertex]

theorem nodal (r : Fin 3) : p2 f t (vertex r) = (f (node t r r):ℝ) := by
  simp [p2,row,vertex,net]

theorem pol_mid (i j : Fin 3) (z : Fin 3 → ℝ) :
    pol f t (fun k => (vertex i k + vertex j k)/2) z =
    (pol f t (vertex i) z + pol f t (vertex j) z) / 2 := by
  simp only [pol,←Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem mid_nodal (i j : Fin 3) :
    p2 f t (fun k => (vertex i k + vertex j k)/2) = (f (node t i j):ℝ) := by
  by_cases hij : i=j
  · subst j
    rw [show (fun k => (vertex i k + vertex i k)/2) = vertex i by ext k; dsimp; ring]
    exact nodal f t i
  rw [p2,pol_mid,pol_symm f t (vertex i),pol_symm f t (vertex j),pol_mid,pol_mid,
      pol_symm f t (vertex j) (vertex i)]
  simp [row,vertex,net,hij]
  ring

/-- Reference RT0 basis vector is (x,y) minus the vertex opposite the face. -/
def dr (r : Fin 3) (v : Fin 3 → ℝ) : ℝ :=
  2*p2 f t v - pol f t (vertex r) v

theorem pol_derivative (v z : Fin 3 → ℝ) :
    HasDerivAt (fun s : ℝ => p2 f t (fun i => v i + s*z i)) (pol f t z v) 0 := by
  have h (i : Fin 3) : HasDerivAt (fun s : ℝ => v i + s*z i) (z i) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (z i)).const_add (v i))
  have hd := (HasDerivAt.sum (u:=Finset.univ) fun i _ =>
    HasDerivAt.sum (u:=Finset.univ) fun j _ =>
      ((h i).const_mul (net f t i j:ℝ)).mul (h j)).div_const (2:ℝ)
  convert hd using 1
  simp only [zero_mul,add_zero,Finset.sum_add_distrib]
  change pol f t z v = (pol f t z v + pol f t v z)/2
  rw [pol_symm f t v z]
  ring

theorem dr_eq (r : Fin 3) (v : Fin 3 → ℝ) :
    dr f t r v = pol f t (v-vertex r) v := by
  rw [pol_sub,dr,p2]
  ring

theorem dr_ray (r : Fin 3) (v : Fin 3 → ℝ) :
    HasDerivAt (fun s : ℝ => p2 f t (fun i => v i + s*(v i - vertex r i)))
      (dr f t r v) 0 := by
  rw [dr_eq]
  exact pol_derivative f t v (v-vertex r)

theorem dr_cartesian (r : Fin 3) (x y : ℝ) :
    HasDerivAt (fun s : ℝ => p2 f t
      (coord (x+s*(x-vertex r 1)) (y+s*(y-vertex r 2))))
        (dr f t r (coord x y)) 0 := by
  simp_rw [bary_ray]
  exact dr_ray f t r (coord x y)

end Kasumi.CaseForce.Patch
#print axioms Kasumi.CaseForce.Patch.vertex_coord
#print axioms Kasumi.CaseForce.Patch.bary_ray
#print axioms Kasumi.CaseForce.Patch.node_symm
#print axioms Kasumi.CaseForce.Patch.net_symm
#print axioms Kasumi.CaseForce.Patch.pol_symm
#print axioms Kasumi.CaseForce.Patch.pol_sub
#print axioms Kasumi.CaseForce.Patch.row
#print axioms Kasumi.CaseForce.Patch.nodal
#print axioms Kasumi.CaseForce.Patch.pol_mid
#print axioms Kasumi.CaseForce.Patch.mid_nodal
#print axioms Kasumi.CaseForce.Patch.pol_derivative
#print axioms Kasumi.CaseForce.Patch.dr_eq
#print axioms Kasumi.CaseForce.Patch.dr_ray
#print axioms Kasumi.CaseForce.Patch.dr_cartesian
