import PhaseODE
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp

/-! Pressure correction on any finite mesh. B includes signs and geometric
factors. Pressures are unrestricted. The cell storage coefficient may
vanish identically. All certificates use a frozen face metric. -/
noncomputable section
namespace Kasumi.FluxBound
open Finset

structure Data (C F : Type*) where
  B : C → F → ℝ
  W : F → ℝ
  σ : C → ℝ
  u : F → ℝ
  pos : ∀ f, 0 < W f
  nonneg : ∀ i, 0 ≤ σ i

variable {C F : Type*} [Fintype C] [Fintype F] (g : Data C F)

def dot (x y : C → ℝ) := ∑ i, x i * y i
def divg (v : F → ℝ) (i : C) := ∑ f, g.B i f * v f
def grad (x : C → ℝ) (f : F) := ∑ i, g.B i f * x i
def correction (x : C → ℝ) (f : F) := g.W f * grad g x f
def flux (x : C → ℝ) := g.u - correction g x
def load (h : F → ℝ) (t : C → ℝ) (i : C) := divg g h i + g.σ i * t i
def A (x : C → ℝ) := load g (correction g x) x
def rhs := divg g g.u
def residual (p : C → ℝ) (i : C) := divg g (flux g p) i - g.σ i*p i

def kinetic (v : F → ℝ) := ∑ f, (v f)^2 / g.W f
def storage (t : C → ℝ) := ∑ i, g.σ i * (t i)^2
def cost (h : F → ℝ) (t : C → ℝ) := kinetic g h + storage g t
def energy (s : C → ℝ) := (∑ f, g.W f * (grad g s f)^2) + storage g s
def drop (p : C → ℝ) := (kinetic g g.u - kinetic g (flux g p) - storage g p) / 2
def test (r s : C → ℝ) := 2 * dot s r - energy g s

omit [Fintype C] in
theorem div_sub (x y : F → ℝ) : divg g (x-y) = divg g x - divg g y := by
  funext i
  simp [divg,mul_sub,sum_sub_distrib]

omit [Fintype F] in
theorem grad_sub (x y : C → ℝ) : grad g (x-y) = grad g x - grad g y := by
  funext f
  simp [grad,mul_sub,sum_sub_distrib]

omit [Fintype F] in
theorem correction_sub (x y : C → ℝ) :
    correction g (x-y) = correction g x - correction g y := by
  funext f
  simp [correction,grad_sub,mul_sub]

theorem A_sub (x y : C → ℝ) : A g (x-y) = A g x - A g y := by
  funext i
  simp only [A,load,correction_sub,div_sub,Pi.sub_apply]
  ring

theorem identity (p : C → ℝ) : residual g p = rhs g - A g p := by
  funext i
  simp only [residual,rhs,flux,A,load,div_sub,Pi.sub_apply]
  ring

theorem target (p : C → ℝ) :
    (∀ i, divg g (flux g p) i = g.σ i*p i) ↔ A g p = rhs g := by
  have h : (∀ i, divg g (flux g p) i = g.σ i*p i) ↔ residual g p = 0 := by
    simp [funext_iff,residual,sub_eq_zero]
  rw [h,identity,sub_eq_zero,eq_comm]

theorem adjoint (s : C → ℝ) (h : F → ℝ) :
    dot s (divg g h) = ∑ f, grad g s f * h f := by
  simp only [dot,divg,grad,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem pair (s : C → ℝ) (h : F → ℝ) (t : C → ℝ) :
    dot s (load g h t) = (∑ f, grad g s f * h f) + ∑ i, g.σ i*s i*t i := by
  rw [←adjoint]
  simp only [dot,load,mul_add,sum_add_distrib]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by ring)

theorem symmetry (s t : C → ℝ) : dot s (A g t) = dot t (A g s) := by
  rw [A,A,pair,pair]
  unfold correction
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => by ring) (sum_congr rfl fun _ _ => by ring)

theorem quadratic (s : C → ℝ) : dot s (A g s) = energy g s := by
  rw [A,pair,energy,storage]
  unfold correction
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => by ring) (sum_congr rfl fun _ _ => by ring)

theorem exact_cost (s : C → ℝ) : cost g (correction g s) s = energy g s := by
  rw [cost,energy,kinetic]
  refine congrArg (· + _) (sum_congr rfl fun f _ => ?_)
  rw [correction]
  have hw := g.pos f
  field_simp
  ring

theorem positive (h : F → ℝ) (t : C → ℝ) : 0 ≤ cost g h t :=
  add_nonneg (sum_nonneg fun f _ => div_nonneg (sq_nonneg _) (g.pos f).le)
    (sum_nonneg fun i _ => mul_nonneg (g.nonneg i) (sq_nonneg _))

theorem nonnegative (s : C → ℝ) : 0 ≤ energy g s := by
  rw [←exact_cost]
  exact positive g _ _

/-- Exact gap between any equilibrated pair and any pressure test. -/
theorem gap (h : F → ℝ) (t s : C → ℝ) :
    cost g h t - test g (load g h t) s = cost g (h-correction g s) (t-s) := by
  have hf : kinetic g h - 2*(∑ f, grad g s f * h f) + (∑ f, g.W f*(grad g s f)^2) =
      kinetic g (h-correction g s) := by
    simp only [kinetic,mul_sum,←sum_sub_distrib,←sum_add_distrib,correction,Pi.sub_apply]
    refine sum_congr rfl fun f _ => ?_
    have hw := g.pos f
    field_simp
    ring
  have ht : storage g t - 2*(∑ i, g.σ i * s i * t i) + storage g s = storage g (t-s) := by
    simp only [storage,mul_sum,←sum_sub_distrib,←sum_add_distrib,Pi.sub_apply]
    exact sum_congr rfl fun _ _ => by ring
  rw [cost,cost,test,pair,energy,←hf,←ht]
  ring

theorem test_remainder (e s : C → ℝ) :
    energy g e - test g (A g e) s = energy g (e-s) := by
  simpa only [A,exact_cost,←correction_sub] using gap g (correction g e) e s

theorem remainder {h : F → ℝ} {t e : C → ℝ} (hl : load g h t = A g e) :
    cost g h t - energy g e = cost g (h-correction g e) (t-e) := by
  have he := gap g h t e
  rw [hl,test,quadratic,show 2*energy g e - energy g e = energy g e by ring] at he
  exact he

theorem extremal {e : C → ℝ} :
    (∀ s, test g (A g e) s ≤ energy g e) ∧ test g (A g e) e = energy g e ∧
    (∀ h t, load g h t = A g e → energy g e ≤ cost g h t) ∧
    load g (correction g e) e = A g e ∧ cost g (correction g e) e = energy g e := by
  refine ⟨fun s => ?_,?_,fun h t he => ?_,rfl,exact_cost g e⟩
  · exact sub_nonneg.mp ((test_remainder g e s).symm ▸ nonnegative g (e-s))
  · rw [test,quadratic]; ring
  · exact sub_nonneg.mp ((remainder g he).symm ▸ positive g _ _)

theorem drop_variational (p : C → ℝ) : 2 * drop g p = test g (rhs g) p := by
  have he : load g g.u 0 = rhs g := by funext i; simp [load,rhs]
  have hg := gap g g.u 0 p
  rw [he,cost,cost,show storage g 0 = 0 by simp [storage],zero_sub,
    show storage g (-p) = storage g p by simp [storage]] at hg
  rw [drop,flux]
  linarith only [hg]

theorem pressure_error {pstar : C → ℝ} (hp : A g pstar = rhs g) (p : C → ℝ) :
    A g (pstar-p) = residual g p ∧
    flux g p-flux g pstar = correction g (pstar-p) ∧
    2*(drop g pstar-drop g p) = energy g (pstar-p) := by
  refine ⟨by rw [A_sub,hp,identity],by rw [correction_sub,flux,flux]; abel,?_⟩
  have he := test_remainder g pstar p
  have hm : test g (rhs g) pstar = energy g pstar := hp ▸ (extremal g (e:=pstar)).2.1
  rw [hp] at he
  rw [mul_sub,drop_variational,drop_variational,hm,he]

theorem enclosure {pstar p s : C → ℝ} {h : F → ℝ} {t : C → ℝ}
    (hp : A g pstar = rhs g) (hl : load g h t = residual g p) :
    0 ≤ drop g pstar-drop g p ∧
    test g (residual g p) s / 2 ≤ drop g pstar-drop g p ∧
    drop g pstar-drop g p ≤ cost g h t / 2 ∧
    cost g h t - test g (residual g p) s = cost g (h-correction g s) (t-s) := by
  obtain ⟨ha,_,he⟩ := pressure_error g hp p
  have hx := extremal g (e:=pstar-p)
  refine ⟨?_,?_,?_,by rw [←hl,gap]⟩
  · linarith only [nonnegative g (pstar-p),he]
  · rw [←ha]
    linarith only [hx.1 s,he]
  · linarith only [hx.2.2.1 h t (hl.trans ha.symm),he]

theorem flux_error {pstar p : C → ℝ} {h : F → ℝ} {t : C → ℝ}
    (hp : A g pstar = rhs g) (hl : load g h t = residual g p) :
    cost g h t =
      kinetic g (flux g p-flux g pstar) + storage g (pstar-p) +
      cost g (h-(flux g p-flux g pstar)) (t-(pstar-p)) := by
  obtain ⟨ha,hf,_⟩ := pressure_error g hp p
  have he := remainder g (hl.trans ha.symm)
  rw [←exact_cost] at he
  rw [hf,←cost,add_comm]
  exact (sub_eq_iff_eq_add.mp he)

/-- A certificate that is always available, with no linear solve.
Additional equilibrated corrections may narrow it. -/
theorem fallback (p : C → ℝ) :
    load g (flux g p) (-p) = residual g p := by
  funext i
  simp [load,residual,sub_eq_add_neg]

/-- The pressure may depend on a gauge. The corrected face field and
the cell storage term do not. -/
theorem one_flux {p q : C → ℝ} (he : A g p = A g q) :
    flux g p = flux g q ∧ ∀ i, g.σ i*p i = g.σ i*q i := by
  have hz : energy g (p-q) = 0 := by
    rw [←quadratic,A_sub,he,sub_self]
    simp [dot]
  have hn (i : C) : 0 ≤ g.σ i*(p i-q i)^2 := mul_nonneg (g.nonneg i) (sq_nonneg _)
  have hw (f : F) : 0 ≤ g.W f * (grad g (p-q) f)^2 :=
    mul_nonneg (g.pos f).le (sq_nonneg _)
  simp only [energy,storage,Pi.sub_apply] at hz
  have hs := sum_nonneg (s:=univ) fun i _ => hn i
  have ht := sum_nonneg (s:=univ) fun f _ => hw f
  constructor
  · funext f
    have h1 := single_le_sum (f:=fun a => g.W a * (grad g (p-q) a)^2)
      (fun a _ => hw a) (mem_univ f)
    have h2 : (grad g (p-q) f)^2 = 0 :=
      (mul_eq_zero.mp (show g.W f * (grad g (p-q) f)^2 = 0 by
        exact le_antisymm (h1.trans (le_of_add_le_of_nonneg_left hz.le hs)) (hw f))).resolve_left (g.pos f).ne'
    have hd := sq_eq_zero_iff.mp h2
    rw [grad_sub,Pi.sub_apply,sub_eq_zero] at hd
    simp [flux,correction,hd]
  intro i
  have h1 := single_le_sum (f:=fun a => g.σ a*(p a-q a)^2)
    (fun a _ => hn a) (mem_univ i)
  have h2 : g.σ i * (p i-q i)^2 = 0 := by
    exact le_antisymm (h1.trans (le_of_add_le_of_nonneg_right hz.le ht)) (hn i)
  rcases mul_eq_zero.mp h2 with h|h
  · rw [h,zero_mul,zero_mul]
  rw [sub_eq_zero.mp (sq_eq_zero_iff.mp h)]


def system : (C → ℝ) →ₗ[ℝ] (C → ℝ) where
  toFun := A g
  map_add' p q := by
    have h := A_sub g (p+q) q
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  map_smul' α p := by
    funext i
    have h (f : F) : grad g (α • p) f = α * grad g p f := by
      simp only [grad,Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp only [A,load,divg,correction,h,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum,
      RingHom.id_apply]
    exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => by ring) (by ring)

theorem null_grad {q : C → ℝ} (hq : A g q = 0) : grad g q = 0 := by
  have hz : A g 0 = 0 := map_zero (system g)
  have he := (one_flux g (hq.trans hz.symm)).1
  funext f
  have hd : g.W f * grad g q f = 0 := by
    simpa [flux,correction,grad] using congrFun he f
  exact (mul_eq_zero.mp hd).resolve_left (g.pos f).ne'

omit [Fintype F] in
theorem dot_zero {s : C → ℝ} (h : dot s s = 0) : s = 0 := by
  funext i
  have hs : s i * s i ≤ dot s s :=
    single_le_sum (f:=fun j => s j*s j) (fun j _ => mul_self_nonneg (s j)) (mem_univ i)
  exact mul_self_eq_zero.mp (le_antisymm (hs.trans h.le) (mul_self_nonneg _))

/-- The pressure problem is always compatible, including disconnected
graphs, closed domains and zero acoustic storage. -/
theorem solvable : ∃ p, A g p = rhs g := by
  let L := system g
  have dis : Disjoint (LinearMap.range L) (LinearMap.ker L) := by
    rw [Submodule.disjoint_def]
    rintro y ⟨x,hx⟩ hy
    have hz : A g y = 0 := LinearMap.mem_ker.mp hy
    have hx' : A g x = y := hx
    apply dot_zero
    rw [←hx',symmetry,show A g (A g x) = 0 by rw [hx',hz]]
    simp [dot]
  have top : LinearMap.range L ⊔ LinearMap.ker L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have he := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range L) (LinearMap.ker L)
    rw [dis.eq_bot,L.finrank_range_add_finrank_ker] at he
    simpa using he
  have hr : rhs g ∈ LinearMap.range L ⊔ LinearMap.ker L := by rw [top]; exact Submodule.mem_top
  obtain ⟨x,⟨p,hp⟩,y,hy,hxy⟩ := Submodule.mem_sup.mp hr
  have hp' : A g p = x := hp
  have hz : A g y = 0 := LinearMap.mem_ker.mp hy
  have h0 : dot y (rhs g) = 0 := by rw [rhs,adjoint,null_grad g hz]; simp
  have h1 : dot y x = 0 := by rw [←hp',symmetry,hz]; simp [dot]
  have h2 : y = 0 := by
    apply dot_zero
    rw [←hxy] at h0
    simp only [dot,Pi.add_apply,mul_add,sum_add_distrib] at h0
    have hs : dot y x + dot y y = 0 := h0
    rwa [h1,zero_add] at hs
  rw [h2,add_zero] at hxy
  exact ⟨p,hp'.trans hxy⟩


section Chain
variable {n : ℕ}

def pad (x : Fin (n+1) → ℝ) (i : ℕ) : ℝ := if hi : i < n+1 then x ⟨i,hi⟩ else 0

def running (x : Fin (n+1) → ℝ) (k : Fin n) :=
  ∑ j ∈ range (k.val+1), pad x j

theorem nat_prefix (x y : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ range m, (∑ i ∈ range (j+1), x i) * (y j-y (j+1))) =
      (∑ j ∈ range (m+1), x j*y j) - (∑ j ∈ range (m+1), x j)*y m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun j => x j*y j) (m+1),
      sum_range_succ x (m+1)]
    ring

theorem prefix_formula (x y : Fin (n+1) → ℝ) :
    (∑ k : Fin n, running x k * (y k.castSucc - y k.succ)) =
      (∑ j, x j*y j) - (∑ j, x j)*y (Fin.last n) := by
  have he := nat_prefix (pad x) (pad y) n
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range] at he
  have hp (j : Fin (n+1)) : pad x j = x j := by simp [pad]
  have hq (j : Fin (n+1)) : pad y j = y j := by simp [pad]
  have hj (k : Fin n) : pad y k = y k.castSucc := hq k.castSucc
  have hk (k : Fin n) : pad y (k.val+1) = y k.succ := hq k.succ
  have hl : pad y n = y (Fin.last n) := hq (Fin.last n)
  simpa only [running,hp,hq,hj,hk,hl] using he

/-- An oriented chain visiting each cell once. Consecutive cells
are linked by a column of B up to a signed geometric factor. -/
structure Chain (g : Data C F) (n : ℕ) where
  cells : Fin (n+1) ≃ C
  edge : Fin n → F
  scale : Fin n → ℝ
  incidence : ∀ i k, g.B i (edge k) * scale k =
    (open Classical in if i = cells k.castSucc then (1:ℝ) else 0) -
    (open Classical in if i = cells k.succ then (1:ℝ) else 0)

def route (c : Chain g n) (r : C → ℝ) (f : F) :=
  open Classical in
  ∑ k : Fin n, if c.edge k = f then
    c.scale k * running (fun j => r (c.cells j)) k else 0

omit [Fintype C] in
theorem route_sum (c : Chain g n) (r : C → ℝ) (i : C) :
    divg g (route g c r) i =
      (∑ k : Fin n, running (fun j => r (c.cells j)) k *
        ((open Classical in if i = c.cells k.castSucc then (1:ℝ) else 0) -
         (open Classical in if i = c.cells k.succ then (1:ℝ) else 0))) := by
  classical
  simp only [divg,route,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
  rw [←c.incidence i k]
  ring

theorem chain_div (c : Chain g n) (r : C → ℝ) (i : C) :
    divg g (route g c r) i = r i - (∑ j, r j) *
      (open Classical in if i = c.cells (Fin.last n) then (1:ℝ) else 0) := by
  classical
  have h := prefix_formula (fun j => r (c.cells j)) (fun j => if i = c.cells j then 1 else 0)
  have hu := Fintype.sum_equiv c.cells (fun j => r (c.cells j)) r (fun _ => rfl)
  have he := Fintype.sum_equiv c.cells
    (fun j => r (c.cells j)*(if i = c.cells j then (1:ℝ) else 0))
    (fun j => r j*(if i = j then (1:ℝ) else 0)) (fun _ => rfl)
  rw [he,hu] at h
  rw [route_sum,h]
  simp [mul_ite]

theorem balanced (c : Chain g n) (r : C → ℝ) (hr : ∑ i, r i = 0) :
    load g (route g c r) 0 = r := by
  funext i
  simp [load,chain_div,hr]

/-- Closed incidence columns and zero storage automatically give
a compatible right-hand side for each pressure iterate. -/
theorem closed (hc : ∀ f, ∑ i, g.B i f = 0) (hs : ∀ i, g.σ i = 0)
    (p : C → ℝ) : ∑ i, residual g p i = 0 := by
  simp only [residual,hs,zero_mul,sub_zero,divg]
  rw [sum_comm]
  simp only [←sum_mul,hc,zero_mul,sum_const_zero]

theorem chain_bound (c : Chain g n) (hc : ∀ f, ∑ i, g.B i f = 0)
    (hs : ∀ i, g.σ i = 0) (p : C → ℝ) {pstar : C → ℝ}
    (hp : A g pstar = rhs g) :
    0 ≤ drop g pstar-drop g p ∧
    drop g pstar-drop g p ≤ kinetic g (route g c (residual g p)) / 2 := by
  have hb := enclosure g (s:=0) hp (balanced g c (residual g p) (closed g hc hs p))
  exact ⟨hb.1,by simpa [cost,storage] using hb.2.2.1⟩



def meanShift (r : C → ℝ) : ℝ := (∑ i, r i) / (∑ i, g.σ i)
def centered (r : C → ℝ) (i : C) := r i - g.σ i * meanShift g r

theorem lifted (c : Chain g n) (r : C → ℝ) (hr : (∑ i, r i) = 0 ∨ (∑ i, g.σ i) ≠ 0) :
    load g (route g c (centered g r)) (fun _ => meanShift g r) = r := by
  have hz : (∑ i, centered g r i) = 0 := by
    rw [show (∑ i, centered g r i) = (∑ i, r i) - (∑ i, g.σ i)*meanShift g r
      by simp [centered,sum_sub_distrib,sum_mul]]
    rcases hr with h|h
    · simp [meanShift,h]
    rw [meanShift,mul_div_cancel₀ _ h,sub_self]
  funext i
  rw [load,chain_div,hz,zero_mul,sub_zero,centered,sub_add_cancel]

theorem compatible (hc : ∀ f, ∑ i, g.B i f = 0) (p : C → ℝ) :
    (∑ i, residual g p i) = 0 ∨ (∑ i, g.σ i) ≠ 0 := by
  by_cases h : (∑ i, g.σ i) = 0
  · left
    apply closed g hc _ p
    intro i
    have he : g.σ i ≤ ∑ j, g.σ j :=
      single_le_sum (f:=g.σ) (fun j _ => g.nonneg j) (mem_univ i)
    exact le_antisymm (he.trans h.le) (g.nonneg i)
  exact Or.inr h

end Chain

theorem correction_balance {p : C → ℝ} {h : F → ℝ} {t : C → ℝ} :
    load g h t = residual g p ↔
      ∀ i, divg g (flux g p - h) i = g.σ i * ((p+t) i) := by
  simp only [funext_iff,load,residual,div_sub,Pi.sub_apply,Pi.add_apply]
  apply forall_congr'
  intro i
  constructor <;> intro h₀ <;> linarith only [h₀]

theorem repair {pstar p : C → ℝ} {h : F → ℝ} {t : C → ℝ}
    (hp : A g pstar = rhs g) (hl : load g h t = residual g p) :
    (∀ i, divg g (flux g p-h) i = g.σ i*((p+t) i)) ∧
    cost g ((flux g p-h)-flux g pstar) (p+t-pstar) + energy g (pstar-p) =
      cost g h t := by
  refine ⟨(correction_balance g).mp hl,?_⟩
  have h1 := remainder g (hl.trans (pressure_error g hp p).1.symm)
  have h2 := (pressure_error g hp p).2.1
  have he : (flux g p-h)-flux g pstar = -(h-correction g (pstar-p)) := by
    rw [←h2]
    abel
  have ht : p+t-pstar = t-(pstar-p) := by abel
  have hn (v : F → ℝ) (s : C → ℝ) : cost g (-v) s = cost g v s := by simp [cost,kinetic]
  rw [he,ht,hn,←h1,sub_add_cancel]

/-- Every pressure iterate on a closed grid admits an exactly balanced
repair. The computable certificate controls both the unrepaired and
the repaired errors in the same weighted norm. -/
theorem prefix_repair {n : ℕ} (c : Chain g n) (hc : ∀ f, ∑ i, g.B i f = 0)
    (p : C → ℝ) :
    let r := residual g p
    let h := route g c (centered g r)
    let t : C → ℝ := fun _ => meanShift g r
    (∀ i, divg g (flux g p-h) i = g.σ i*((p+t) i)) ∧
    (∃ pstar, A g pstar = rhs g) ∧
    ∀ pstar, A g pstar = rhs g →
      0 ≤ drop g pstar-drop g p ∧
      cost g ((flux g p-h)-flux g pstar) (p+t-pstar) +
        2*(drop g pstar-drop g p) = cost g h t ∧
      2*(drop g pstar-drop g p) ≤ cost g h t := by
  intro r h t
  have hl : load g h t = residual g p := lifted g c r (compatible g hc p)
  refine ⟨(correction_balance g).mp hl,solvable g,fun pstar hp => ?_⟩
  have he := (repair g hp hl).2
  rw [←(pressure_error g hp p).2.2] at he
  exact ⟨(enclosure g (s:=0) hp hl).1,he,le_of_add_le_of_nonneg_right he.le (positive g _ _)⟩
end Kasumi.FluxBound
#print axioms Kasumi.FluxBound.div_sub
#print axioms Kasumi.FluxBound.grad_sub
#print axioms Kasumi.FluxBound.correction_sub
#print axioms Kasumi.FluxBound.A_sub
#print axioms Kasumi.FluxBound.identity
#print axioms Kasumi.FluxBound.target
#print axioms Kasumi.FluxBound.adjoint
#print axioms Kasumi.FluxBound.pair
#print axioms Kasumi.FluxBound.symmetry
#print axioms Kasumi.FluxBound.quadratic
#print axioms Kasumi.FluxBound.exact_cost
#print axioms Kasumi.FluxBound.positive
#print axioms Kasumi.FluxBound.nonnegative
#print axioms Kasumi.FluxBound.gap
#print axioms Kasumi.FluxBound.test_remainder
#print axioms Kasumi.FluxBound.remainder
#print axioms Kasumi.FluxBound.extremal
#print axioms Kasumi.FluxBound.drop_variational
#print axioms Kasumi.FluxBound.pressure_error
#print axioms Kasumi.FluxBound.enclosure
#print axioms Kasumi.FluxBound.flux_error
#print axioms Kasumi.FluxBound.fallback
#print axioms Kasumi.FluxBound.one_flux
#print axioms Kasumi.FluxBound.null_grad
#print axioms Kasumi.FluxBound.dot_zero
#print axioms Kasumi.FluxBound.solvable
#print axioms Kasumi.FluxBound.nat_prefix
#print axioms Kasumi.FluxBound.prefix_formula
#print axioms Kasumi.FluxBound.route_sum
#print axioms Kasumi.FluxBound.chain_div
#print axioms Kasumi.FluxBound.balanced
#print axioms Kasumi.FluxBound.closed
#print axioms Kasumi.FluxBound.chain_bound
#print axioms Kasumi.FluxBound.lifted
#print axioms Kasumi.FluxBound.compatible
#print axioms Kasumi.FluxBound.correction_balance
#print axioms Kasumi.FluxBound.repair
#print axioms Kasumi.FluxBound.prefix_repair
