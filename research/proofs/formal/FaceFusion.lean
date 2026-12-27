import FluxBound

/-! Collocated velocity prediction and face-based pressure correction at a
single frozen step. M may be nonsymmetric. K (cell pressure correction)
need not commute with the interpolation I. A gauge is never fixed here. -/
noncomputable section
namespace Kasumi.FaceFusion
open FluxBound

variable {V C F : Type*} [AddCommGroup V] [Module ℝ V]
    (M : V →ₗ[ℝ] V) (K : (C → ℝ) →ₗ[ℝ] V) (I : V →ₗ[ℝ] (F → ℝ))
    (u R : V) (p₀ : C → ℝ)

def predict (δ : V) := u+δ+K p₀
def increment (w : V) := w-u-K p₀
def source := M (u+K p₀)+R-K p₀

theorem invert (δ w : V) :
    increment K u p₀ (predict K u p₀ δ) = δ ∧
    predict K u p₀ (increment K u p₀ w) = w := by
  unfold increment predict
  constructor <;> abel

theorem velocity (δ : V) (φ : C → ℝ) :
    u+δ-K φ = predict K u p₀ δ-K (p₀+φ) := by
  rw [predict,map_add]
  abel

theorem predictor_residual (δ : V) :
    R-K p₀-M δ = source M K u R p₀ - M (predict K u p₀ δ) := by
  simp only [source,predict,map_add]
  abel

variable [Fintype C] [Fintype F] (g : Data C F)

/-- Input after canceling the cell pressure term, before subtracting
the face term. Keep the fixed gradient, weights and storage unchanged. -/
def data (w : V) : Data C F := {g with u := I w}

def provisional (w : V) := I w - correction g p₀

def pressureSource (w : V) (i : C) :=
  divg g (provisional I p₀ g w) i - g.σ i*p₀ i

omit [Fintype F] in
theorem face (w : V) (φ : C → ℝ) :
    provisional I p₀ g w - correction g φ = flux (data I g w) (p₀+φ) := by
  have h := correction_sub g (p₀+φ) p₀
  rw [add_sub_cancel_left] at h
  change I w - correction g p₀ - correction g φ = I w - correction g (p₀+φ)
  rw [h]
  abel

theorem pressure_residual (w : V) (φ : C → ℝ) :
    pressureSource I p₀ g w - A g φ = divg g (I w) - A g (p₀+φ) := by
  have h := A_sub g (p₀+φ) p₀
  rw [add_sub_cancel_left] at h
  have hs : pressureSource I p₀ g w = divg g (I w) - A g p₀ :=
    identity (data I g w) p₀
  rw [hs,h]
  abel

theorem continuity (w : V) (φ : C → ℝ) (i : C) :
    divg g (provisional I p₀ g w - correction g φ) i - g.σ i*(p₀+φ) i =
      (pressureSource I p₀ g w - A g φ) i := by
  rw [face,pressure_residual]
  exact congrFun (identity (data I g w) (p₀+φ)) i

def Split (δ : V) (φ : C → ℝ) : Prop :=
  M δ = R-K p₀ ∧ A g φ = pressureSource I p₀ g (predict K u p₀ δ)
def Fused (w : V) (p : C → ℝ) : Prop :=
  M w = source M K u R p₀ ∧ A g p = divg g (I w)

theorem forward (δ : V) (φ : C → ℝ) :
    Split M K I u R p₀ g δ φ ↔ Fused M K I u R p₀ g (predict K u p₀ δ) (p₀+φ) := by
  unfold Split Fused
  rw [eq_comm (a := M δ),eq_comm (a := A g φ),eq_comm (a := M (predict K u p₀ δ)),
    eq_comm (a := A g (p₀+φ)),←sub_eq_zero,←sub_eq_zero (a := pressureSource I p₀ g _),
    predictor_residual,pressure_residual,sub_eq_zero,sub_eq_zero]

theorem reverse (w : V) (p : C → ℝ) :
    Fused M K I u R p₀ g w p ↔ Split M K I u R p₀ g (increment K u p₀ w) (p-p₀) := by
  rw [forward,(invert K u p₀ 0 w).2,add_sub_cancel]

theorem exists_fused (hM : Function.Surjective M) :
    ∃ w p, Fused M K I u R p₀ g w p := by
  obtain ⟨w,h⟩ := hM (source M K u R p₀)
  obtain ⟨p,hp⟩ := solvable (data I g w)
  exact ⟨w,p,h,hp⟩

/-- The pressure system's residual may be evaluated directly on the
corrected faces. Both estimates use exactly the same measured defect. -/
theorem heat (w : V) (φ s : C → ℝ) (h : F → ℝ) (t : C → ℝ)
    (hl : load g h t = pressureSource I p₀ g w - A g φ) :
    let d := data I g w
    ∀ q, A g q = divg g (I w) →
    test g (pressureSource I p₀ g w - A g φ) s / 2 ≤ drop d q-drop d (p₀+φ) ∧
    drop d q-drop d (p₀+φ) ≤ cost g h t / 2 := by
  intro d q hq
  have he : pressureSource I p₀ g w - A g φ = residual d (p₀+φ) := by
    rw [pressure_residual,identity]
    rfl
  rw [he]
  have hq' : A d q = rhs d := hq
  have hl' : load d h t = residual d (p₀+φ) := hl.trans he
  have b := enclosure d (s:=s) hq' hl'
  exact ⟨b.2.1,b.2.2.1⟩


/-- Joint error with two inexact solves. The exact predictor is z. q is
the exact pressure for the *computed* w. The loss from projecting the
predictor defect is subtracted, so no factor of two is necessary. -/
theorem orthogonal (w z : V) (p q a : C → ℝ)
    (hq : A g q = divg g (I w)) (ha : A g a = divg g (I z)) :
    cost g (flux (data I g w) p - flux (data I g z) a) (a-p) + energy g (q-a) =
      kinetic g (I (w-z)) + energy g (q-p) := by
  have hd : load g (I (w-z)) 0 = A g (q-a) := by
    rw [A_sub,hq,ha,map_sub,←div_sub]
    funext i
    simp [load]
  have hg := gap g (I (w-z)) 0 (p-a)
  have he := test_remainder g (q-a) (p-a)
  have hf : I (w-z) - correction g (p-a) =
      flux (data I g w) p - flux (data I g z) a := by
    rw [map_sub,correction_sub]
    change I w - I z - (correction g p-correction g a) =
      I w-correction g p-(I z-correction g a)
    abel
  have hz : cost g (I (w-z)) 0 = kinetic g (I (w-z)) := by simp [cost,storage]
  rw [hd,hf,hz,show (0 : C → ℝ) - (p-a) = a-p by abel] at hg
  rw [show q-a-(p-a) = q-p by abel] at he
  linarith only [he,hg]

/-- A feasible pair for the **computed** predictor suffices. -/
theorem joint (w z : V) (p a : C → ℝ)
    (ha : A g a = divg g (I z)) (h : F → ℝ) (t : C → ℝ)
    (hl : load g h t = divg g (I w) - A g p) :
    cost g (flux (data I g w) p - flux (data I g z) a) (a-p) ≤
      kinetic g (I (w-z)) + cost g h t := by
  obtain ⟨q,hq⟩ := solvable (data I g w)
  have hq' : A g q = divg g (I w) := hq
  have he := orthogonal I g w z p q a hq' ha
  have hk : load g h t = A g (q-p) := by rw [A_sub,hq',hl]
  linarith only [he,nonnegative g (q-a),(extremal g (e:=q-p)).2.2.1 h t hk]

section Envelope
open Finset
variable {J : Type*} [Fintype J]

def applyRows (b : F → J → ℝ) (x : J → ℝ) (f : F) := ∑ j, b f j*x j
def major (b : F → J → ℝ) (e : J → ℝ) (f : F) := ∑ j, |b f j| * e j

omit [Fintype C] [Fintype F] in
theorem row_bound (b : F → J → ℝ) (x e : J → ℝ) (hx : ∀ j, |x j| ≤ e j)
    (f : F) : |applyRows b x f| ≤ major b e f := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)

/- A comparison inequality for a real predictor in diagonal-minus-
coupling form. Strict row dominance, with arbitrary signed couplings. -/
omit [Fintype C] [Fintype F] in
theorem compare_rows (d : J → ℝ) (b : J → J → ℝ)
    (hd : ∀ j, (∑ k, |b j k|) < d j) (x e : J → ℝ)
    (he : ∀ j, |d j*x j - applyRows b x j| + major b e j ≤ d j*e j) :
    ∀ j, |x j| ≤ e j := by
  intro k
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => |x i|-e i) ⟨k,mem_univ k⟩
  have hn : 0 < d j := (sum_nonneg (fun i _ => abs_nonneg (b j i))).trans_lt (hd j)
  by_contra! h
  let m := |x j|-e j
  have hm : 0 < m := (sub_pos.mpr h).trans_le (hj k (mem_univ k))
  have hx (i : J) : |x i| ≤ e i + m := by
    have hji : |x i|-e i ≤ m := hj i (mem_univ i)
    linarith only [hji]
  have hu := row_bound b x (fun i => e i + m) hx j
  have hb : major b (fun i => e i + m) j = major b e j + (∑ i, |b j i|)*m := by
    simp [major,mul_add,sum_add_distrib,sum_mul]
  rw [hb] at hu
  have hf := abs_add (d j*x j - applyRows b x j) (applyRows b x j)
  rw [sub_add_cancel,abs_mul,abs_of_pos hn] at hf
  have ht := mul_lt_mul_of_pos_right (hd j) hm
  unfold m at hu ht
  rw [mul_sub] at hu
  rw [mul_sub,mul_sub] at ht
  linarith only [hu,he j,hf,ht]

omit [Fintype C] in
theorem major_cost (v a : F → ℝ) (hv : ∀ f, |v f| ≤ a f) :
    kinetic g v ≤ kinetic g a := by
  exact sum_le_sum fun f _ => div_le_div_of_nonneg_right
    (by simpa using pow_le_pow_left₀ (abs_nonneg (v f)) (hv f) 2) (g.pos f).le


/-- Simultaneous guaranteed upper bound. Inputs are a stopped predicted
velocity w, stopped pressure p, local majorants e and one feasible repair
of the measured continuity defect. No exact solution enters either test. -/
theorem certificate (N : (J → ℝ) →ₗ[ℝ] (J → ℝ))
    (P : (J → ℝ) →ₗ[ℝ] (F → ℝ)) (d : J → ℝ) (b : J → J → ℝ) (L : F → J → ℝ)
    (hn : ∀ x j, N x j = d j*x j-applyRows b x j)
    (hi : ∀ x, P x = applyRows L x)
    (hd : ∀ j, (∑ k, |b j k|) < d j)
    (s w e : J → ℝ) (p : C → ℝ) (h : F → ℝ) (t : C → ℝ)
    (he : ∀ j, |N w j-s j| + major b e j ≤ d j*e j)
    (hl : load g h t = divg g (P w) - A g p) :
    ∀ z a, N z = s → A g a = divg g (P z) →
    cost g (flux (data P g w) p - flux (data P g z) a) (a-p) ≤
      kinetic g (major L e) + cost g h t := by
  intro z a hz ha
  have hx : ∀ j, |(w-z) j| ≤ e j := by
    apply compare_rows d b hd
    intro j
    rw [←hn,map_sub,Pi.sub_apply,hz]
    exact he j
  apply (joint P g w z p a ha h t hl).trans
  apply add_le_add_right
  rw [hi]
  exact major_cost g _ _ (row_bound L (w-z) e hx)

/- The constant candidate e is certified by row margins alone. -/
omit [Fintype C] [Fintype F] in
theorem uniform (d : J → ℝ) (b : J → J → ℝ) (r : J → ℝ) (e : ℝ)
    (hr : ∀ j, |r j| ≤ (d j - ∑ k, |b j k|) * e) :
    ∀ j, |r j| + major b (fun _ => e) j ≤ d j*e := by
  intro j
  have hj := hr j
  rw [sub_mul] at hj
  rw [major,←sum_mul]
  exact le_sub_iff_add_le.mp hj


omit [Fintype C] [Fintype F] in
theorem predictor_bijective (N : (J → ℝ) →ₗ[ℝ] (J → ℝ))
    (d : J → ℝ) (b : J → J → ℝ)
    (hn : ∀ x j, N x j = d j*x j-applyRows b x j)
    (hd : ∀ j, (∑ k, |b j k|) < d j) : Function.Bijective N := by
  have hinj : Function.Injective N := by
    intro x y h
    have he : ∀ j, |(x-y) j| ≤ (0 : ℝ) := by
      apply compare_rows d b hd (x-y) (fun _ => 0)
      intro j
      rw [←hn,map_sub,h,sub_self]
      simp [major]
    exact sub_eq_zero.mp (funext fun j => abs_nonpos_iff.mp (he j))
  exact ⟨hinj,(LinearMap.injective_iff_surjective.mp hinj)⟩

end Envelope

end Kasumi.FaceFusion
#print axioms Kasumi.FaceFusion.invert
#print axioms Kasumi.FaceFusion.velocity
#print axioms Kasumi.FaceFusion.predictor_residual
#print axioms Kasumi.FaceFusion.face
#print axioms Kasumi.FaceFusion.pressure_residual
#print axioms Kasumi.FaceFusion.continuity
#print axioms Kasumi.FaceFusion.forward
#print axioms Kasumi.FaceFusion.reverse
#print axioms Kasumi.FaceFusion.exists_fused
#print axioms Kasumi.FaceFusion.heat
#print axioms Kasumi.FaceFusion.orthogonal
#print axioms Kasumi.FaceFusion.joint
#print axioms Kasumi.FaceFusion.row_bound
#print axioms Kasumi.FaceFusion.compare_rows
#print axioms Kasumi.FaceFusion.major_cost
#print axioms Kasumi.FaceFusion.certificate
#print axioms Kasumi.FaceFusion.uniform
#print axioms Kasumi.FaceFusion.predictor_bijective
