import BandPivotScheme

/-! The constant transverse mode of the three-layer end-matched
problem. We keep all three correction slots, including zero rows. -/
noncomputable section
namespace Kasumi.BandPivot.Layer
open BandGauge
variable {a r t : ℝ}

abbrev Tri := ℝ × ℝ × ℝ
def ones : Tri := (1,1,1)
def first : Tri →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (ℝ × ℝ)
def sum3 : Tri →ₗ[ℝ] ℝ where
  toFun v := v.1+v.2.1+v.2.2
  map_add' v w := by simp; ring
  map_smul' c v := by simp; ring

def dot (x y : Tri) := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2

def path (a t g : ℝ) : Tri →ₗ[ℝ] Tri where
  toFun x := (a*x.1+g*(x.1-x.2.1),
    t*x.2.1+g*(2*x.2.1-x.1-x.2.2),a*x.2.2+g*(x.2.2-x.2.1))
  map_add' v w := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

def base (a : ℝ) := path a a 1
def op (a r t : ℝ) := path a t (2/(1+r))
def ratio (a r t : ℝ) := (6+a)/(6+r*t)

def diag (a r t : ℝ) : Tri →ₗ[ℝ] Tri where
  toFun x := (x.1,r*ratio a r t*x.2.1,x.2.2)
  map_add' v w := by ext <;> simp; ring
  map_smul' c v := by ext <;> simp; ring

def inversePin (a : ℝ) : Tri →ₗ[ℝ] Tri where
  toFun x := (0,(x.2.1-x.1+(x.2.2-x.1)/(1+a))/(3+a),(x.2.2-x.1)/(1+a))
  map_add' v w := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

def columns : Tri →ₗ[ℝ] Tri where
  toFun x := (-x.1+x.2.2,x.1-x.2.1+4*x.2.2,x.2.1+x.2.2)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

def rows (a r t : ℝ) : Tri →ₗ[ℝ] Tri where
  toFun x := ((r-1)/(r+1)*(x.1+ratio a r t*x.2.1),
    -(r-1)/(r+1)*(ratio a r t*x.2.1+x.2.2),(1-ratio a r t)*x.2.1)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

def model (a r t : ℝ) : Scheme Tri :=
  ⟨op a r t,diag a r t,inversePin a,sum3,ones⟩

def preimage (a r t : ℝ) : Tri := (1,1/(r*ratio a r t),1)

theorem symm_path (a t g : ℝ) (x y : Tri) : dot x (path a t g y)=dot (path a t g x) y := by
  simp [dot,path]; ring

theorem energy (a t g : ℝ) (x : Tri) :
    dot x (path a t g x) =
      a*(x.1^2+x.2.2^2)+t*x.2.1^2+g*((x.1-x.2.1)^2+(x.2.2-x.2.1)^2) := by
  simp [dot,path]; ring

theorem constant (a t g : ℝ) : path a t g ones=(a,t,a) := by
  ext <;> norm_num [path,ones]

theorem sum_path (a t g : ℝ) (x : Tri) :
    sum3 (path a t g x)=a*x.1+t*x.2.1+a*x.2.2 := by
  simp [sum3,path]; ring

end Kasumi.BandPivot.Layer
#print axioms Kasumi.BandPivot.Layer.symm_path
#print axioms Kasumi.BandPivot.Layer.energy
#print axioms Kasumi.BandPivot.Layer.constant
#print axioms Kasumi.BandPivot.Layer.sum_path
