import BandGauge

/-! When does the unprojected identity hold? An explicit two-cell counterexample. -/
noncomputable section
namespace Kasumi.BandGauge
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {m l : V →ₗ[ℝ] ℝ} {e z : V} {A K H : V →ₗ[ℝ] V}

theorem iff_scalar (hk : ∀ v, A (K v)=v) (hm : m (A e)≠0) (l : V →ₗ[ℝ] ℝ) (v : V) :
    A (pin K l e v)=project m (A e) v ↔ l (K v) = m v / m (A e) := by
  rw [unprojected hk]
  change v - l (K v) • A e = v - (m v / m (A e)) • A e ↔ _
  constructor
  · intro h
    have hc := congrArg m (sub_right_inj.mp h)
    simp only [map_smul,smul_eq_mul] at hc
    exact mul_right_cancel₀ hm hc
  intro h
  rw [h]

theorem exact_iff (hk : ∀ v, A (K v)=v) (hj : ∀ v, K (A v)=v) (hm : m (A e)≠0)
    (l : V →ₗ[ℝ] ℝ) :
    (∀ v, A (pin K l e v)=project m (A e) v) ↔
      ∀ q, l q=m (A q)/m (A e) := by
  constructor
  · intro h q
    simpa only [hj] using (iff_scalar hk hm l (A q)).mp (h (A q))
  intro h v
  rw [iff_scalar hk hm,h,hk]

abbrev Pair := ℝ × ℝ

def reference : Pair →ₗ[ℝ] Pair where
  toFun q := (2*q.1-q.2,2*q.2-q.1)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' r v := by ext <;> simp <;> ring

def reverseMap : Pair →ₗ[ℝ] Pair where
  toFun q := ((2*q.1+q.2)/3,(q.1+2*q.2)/3)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' r v := by ext <;> simp <;> ring

def total : Pair →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ

theorem example_inverse (v : Pair) : reference (reverseMap v)=v ∧ reverseMap (reference v)=v := by
  constructor <;> ext <;> simp [reference,reverseMap] <;> ring

theorem example_positive {x y : ℝ} (h : (x,y)≠(0,0)) :
    0 < x*(reference (x,y)).1 + y*(reference (x,y)).2 := by
  have hn : 0<x^2+y^2 := by
    by_cases hx : x=0
    · have hy : y≠0 := fun hy => h (by rw [hx,hy])
      positivity
    positivity
  simp [reference]; nlinarith only [hn,sq_nonneg (x-y)]

theorem discrepancy :
    let l := LinearMap.fst ℝ ℝ ℝ
    let H := pin reverseMap l (1,1)
    let z := reference (1,1)
    Base reference H total z ∧
    reference (H (1,0))=(1/3,-2/3) ∧ project total z (1,0)=(1/2,-1/2) ∧
    reference (H (1,0))≠project total z (1,0) := by
  refine ⟨invertible (fun v => (example_inverse v).1) ?_ _,?_⟩ <;>
    norm_num [total,project,reference,pin,reverseMap,Prod.ext_iff]

end Kasumi.BandGauge
#print axioms Kasumi.BandGauge.iff_scalar
#print axioms Kasumi.BandGauge.exact_iff
#print axioms Kasumi.BandGauge.example_inverse
#print axioms Kasumi.BandGauge.example_positive
#print axioms Kasumi.BandGauge.discrepancy
