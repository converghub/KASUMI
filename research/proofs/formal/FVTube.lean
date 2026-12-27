import DefectTube
import Mathlib.Algebra.BigOperators.Option

/-! A reference-free finite-volume error certificate. Coordinates are
shifted by the computed terminal velocities, fixed during each stability
estimate. The shifts are local to each cell and phase, and are also
applied to the conservative right-hand sides. -/
noncomputable section
namespace Kasumi.FVTube
open CompareFV FaceHeat Real Set Finset DefectTube
open StiffPhase (EOS)
variable {C F I A : Type*} [Fintype C] [Fintype F] [Fintype I] [Fintype A]

abbrev Keys (C I A : Type*) := (C × I) × Option (Option A)
abbrev Shift (C I A : Type*) := C → I → A → ℝ

def block (W : A → ℝ) (m : ℝ) (p : A → ℝ) (E : ℝ) : Option (Option A) → ℝ
  | none => m
  | some none => E - ∑ a, (W a*p a - W a^2/2*m)
  | some (some a) => p a - W a*m

def coords (W : Shift C I A) (q : State C I A) (k : Keys C I A) :=
  block (W k.1.1 k.1.2) (q.m k.1.1 k.1.2)
    (fun a => q.m k.1.1 k.1.2 * q.u k.1.1 k.1.2 a) (q.E k.1.1 k.1.2) k.2

def rhs (S : Scheme C F I A) (W : Shift C I A) (t : ℝ) (q : State C I A)
    (k : Keys C I A) :=
  let f := S.faces t q
  let b := S.ports t q
  let c := k.1.1
  let i := k.1.2
  block (W c i) (massRate f c i+b.m c i)
    (fun a => momentumRate q f c i a+b.p c i a) (energyRate q f c i+b.E c i) k.2

omit [Fintype C] in
theorem equation {q : ℝ → State C I A} {S : Scheme C F I A} {t : ℝ}
    (W : Shift C I A) (h : OpenFV.At q (S.faces t (q t)) (S.ports t (q t)) t)
    (k : Keys C I A) : HasDerivAt (fun s => coords W (q s) k) (rhs S W t (q t) k) t := by
  rcases k with ⟨⟨c,i⟩,_|(_|a)⟩
  · exact h.mass c i
  · exact (h.energy c i).sub (HasDerivAt.sum (u:=univ) fun a _ =>
      ((h.momentum c i a).const_mul (W c i a)).sub ((h.mass c i).const_mul (W c i a^2/2)))
  exact (h.momentum c i a).sub ((h.mass c i).const_mul (W c i a))

omit [Fintype C] in
theorem resolved {x y : State C I A} {S : Scheme C F I A} {t h : ℝ}
    (W : Shift C I A) (he : OpenFV.Exact x y (S.faces t y) (S.ports t y) h) :
    DefectTube.defect (coords W) (rhs S W) t h x y = 0 := by
  funext k
  rcases k with ⟨⟨c,i⟩,b⟩
  have hm := he.mass c i
  have hp := he.momentum c i
  have hv := he.energy c i
  rw [OpenFV.massResidual] at hm
  unfold OpenFV.momentumResidual at hp
  unfold OpenFV.energyResidual at hv
  rcases b with _|(_|a)
  · exact hm
  · simp only [DefectTube.defect,coords,rhs,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      block,Pi.zero_apply,mul_sum]
    have hs : (∑ a, (W c i a * (y.m c i * y.u c i a) - W c i a ^ 2 / 2 * y.m c i)) -
        (∑ a, (W c i a * (x.m c i * x.u c i a) - W c i a ^ 2 / 2 * x.m c i)) -
        (∑ a, h * (W c i a * (momentumRate y (S.faces t y) c i a + (S.ports t y).p c i a) -
          W c i a ^ 2/2 * (massRate (S.faces t y) c i + (S.ports t y).m c i))) = 0 := by
      simp only [←sum_sub_distrib]
      refine sum_eq_zero fun a _ => ?_
      linarith only [congrArg (fun z => W c i a*z) (hp a),
        congrArg (fun z => W c i a^2/2*z) hm]
    rw [←mul_sum] at hs
    linarith only [hs,hv]
  simp only [DefectTube.defect,coords,rhs,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    block,Pi.zero_apply]
  linarith only [hp a,congrArg (fun z => W c i a*z) hm]
def linear (d : Keys C I A → ℝ) :=
  ∑ c, ∑ i, d ((c,i),some none)

def remainder (d : Keys C I A → ℝ) (q : State C I A) :=
  ∑ c, ∑ i, (∑ a, d ((c,i),some (some a))^2) / (2*q.m c i)

theorem energies (q : State C I A) :
    internal q = ∑ c, ∑ i, (q.E c i - ∑ a, q.m c i*(q.u c i a)^2/2) := by
  simp only [internal,total,kinetic,sum_sub_distrib]
  rw [sum_comm (f:=fun c i => ∑ a, q.m c i * q.u c i a ^ 2 / 2)]
  congr 1
  exact sum_congr rfl fun i _ => sum_comm

theorem identity (q p : State C I A) (hm : ∀ c i, 0 < q.m c i) :
    internal q-internal p =
      linear (coords p.u q - coords p.u p) - remainder (coords p.u q - coords p.u p) q := by
  rw [energies,energies,linear,remainder,←sum_sub_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [←sum_sub_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [coords,Pi.sub_apply,block]
  rw [Finset.sum_div]
  have he :
      (∑ a, ((q.m c i*q.u c i a-p.u c i a*q.m c i) -
        (p.m c i*p.u c i a-p.u c i a*p.m c i))^2/(2*q.m c i)) =
      ∑ a, (q.m c i*(q.u c i a)^2/2 - p.m c i*(p.u c i a)^2/2 -
        (p.u c i a*(q.m c i*q.u c i a)-p.u c i a^2/2*q.m c i) +
        (p.u c i a*(p.m c i*p.u c i a)-p.u c i a^2/2*p.m c i)) := by
    refine sum_congr rfl fun a _ => ?_
    have h := hm c i
    field_simp
    ring
  rw [he]
  simp only [sum_sub_distrib,sum_add_distrib]
  ring

def count (C I : Type*) [Fintype C] [Fintype I] : ℝ := Fintype.card (C × I)

theorem linear_abs (d : Keys C I A → ℝ) :
    |linear d| ≤ √(count C I) * len d := by
  let e : C × I → ℝ := fun j => d (j,some none)
  have he : linear d = ∑ j, e j := by rw [Fintype.sum_prod_type]; rfl
  have hs : ∑ j, e j ^ 2 ≤ ∑ j, d j ^ 2 := by
    rw [Fintype.sum_prod_type (fun j => d j ^ 2)]
    exact sum_le_sum fun j _ => single_le_sum (f:=fun b => d (j,b) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ (some none))
  have hc : ∑ j, |e j| ≤ √(count C I) * √(∑ j, e j ^ 2) := by
    simpa [count] using Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ => 1) (fun j => |e j|)
  rw [he]
  exact (abs_sum_le_sum_abs _ _).trans (hc.trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hs) (sqrt_nonneg _)))

theorem remainder_bound (d : Keys C I A → ℝ) (q : State C I A) {m : ℝ}
    (hp : 0 < m) (hm : ∀ c i, m ≤ q.m c i) :
    0 ≤ remainder d q ∧ remainder d q ≤ len d ^ 2 / (2*m) := by
  constructor
  · exact sum_nonneg fun c _ => sum_nonneg fun i _ =>
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by norm_num) (hp.le.trans (hm c i)))
  rw [remainder,square,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_div]
  refine sum_le_sum fun c _ => ?_
  rw [Finset.sum_div]
  refine sum_le_sum fun i _ => ?_
  have hc : (∑ a, d ((c,i),some (some a))^2) ≤ ∑ j, d ((c,i),j)^2 := by
    rw [Fintype.sum_option,Fintype.sum_option]
    exact le_add_of_nonneg_of_le (sq_nonneg _) (le_add_of_nonneg_left (sq_nonneg _))
  exact (div_le_div_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
    (show 0 < 2*m by positivity) (by gcongr; exact hm c i : 2*m ≤ 2*q.m c i)).trans
    (div_le_div_of_nonneg_right hc (by positivity))

def error (C I : Type*) [Fintype C] [Fintype I] (m r : ℝ) :=
  √(count C I)*r + r^2/(2*(m-r))

/-- The quadratic correction is one-sided. The lower bound on mass
comes from the computed endpoint and the propagated radius alone. -/
theorem enclose {q p : State C I A} {r m : ℝ}
    (hd : len (coords p.u q - coords p.u p) ≤ r) (hr : r < m)
    (hm : ∀ c i, m ≤ p.m c i) :
    -error C I m r ≤ internal q-internal p ∧ internal q-internal p ≤ √(count C I)*r := by
  let d := coords p.u q-coords p.u p
  have hmin (c : C) (i : I) : m-r ≤ q.m c i := by
    have h : |q.m c i-p.m c i| ≤ r := (component d ((c,i),none)).trans hd
    linarith only [hm c i,(abs_le.mp h).1]
  have hp := sub_pos.mpr hr
  have he := (linear_abs d).trans (mul_le_mul_of_nonneg_left hd (sqrt_nonneg _))
  obtain ⟨ha,hb⟩ := remainder_bound d q hp hmin
  have hc := hb.trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (len_nonneg d) hd 2) (by positivity))
  rw [identity q p (fun c i => hp.trans_le (hmin c i))]
  change -error C I m r ≤ linear d-remainder d q ∧ linear d-remainder d q ≤ √(count C I)*r
  unfold error
  constructor <;> linarith only [abs_le.mp he,ha,hc]

theorem estimate {q p : State C I A} {r m : ℝ}
    (hd : len (coords p.u q-coords p.u p) ≤ r) (hr : r < m) (hm : ∀ c i, m ≤ p.m c i) :
    |internal q-internal p| ≤ error C I m r := by
  have he := enclose hd hr hm
  have h0 := sub_pos.mpr hr
  exact abs_le.mpr ⟨he.1,he.2.trans (le_add_of_nonneg_right (by positivity))⟩

/-- All fields refer to observations, the chosen discrete operator, and
its prescribed domain of stability. Different reconstructions can be used
for the differential and algebraic defects. -/
structure Data (C I A : Type*) where
  semi : ℕ → State C I A
  be : ℕ → State C I A
  curve : ℕ → ℝ → State C I A
  deriv : ℕ → ℝ → Keys C I A → ℝ
  domain : State C I A → Prop
  μ : ℕ → ℝ
  ν : ℕ → ℝ
  ρ : ℕ → ℝ
  massS : ℝ
  massB : ℝ

def continuousRadius (t : ℕ → ℝ) (d : Data C I A) : ℕ → ℝ
  | 0 => 0
  | i+1 => gronwallBound (continuousRadius t d i) (d.μ i) (d.ρ i) (dt t i)

def algebraicRadius (S : Scheme C F I A) (t : ℕ → ℝ) (N : ℕ) (d : Data C I A) : ℕ → ℝ
  | 0 => 0
  | i+1 =>
    let W := (d.be N).u
    let r := DefectTube.defect (coords W) (rhs S W) (t (i+1)) (dt t i) (d.be i) (d.be (i+1))
    (algebraicRadius S t N d i + len r) / (1-dt t i*d.ν i)

def semiError (t : ℕ → ℝ) (N : ℕ) (d : Data C I A) :=
  error C I d.massS (continuousRadius t d N)

def beError (S : Scheme C F I A) (t : ℕ → ℝ) (N : ℕ) (d : Data C I A) :=
  error C I d.massB (algebraicRadius S t N d N)

structure Valid (S : Scheme C F I A) (t : ℕ → ℝ) (N : ℕ) (x : State C I A)
    (d : Data C I A) : Prop where
  initial : d.semi 0 = x ∧ d.be 0 = x
  start : ∀ i < N, d.curve i (t i) = d.semi i
  finish : ∀ i < N, d.curve i (t (i+1)) = d.semi (i+1)
  regionS : ∀ i < N, ∀ s ∈ Icc (t i) (t (i+1)), d.domain (d.curve i s)
  derivative : ∀ i < N, ∀ s ∈ Icc (t i) (t (i+1)), ∀ j,
    HasDerivAt (fun y => coords (d.semi N).u (d.curve i y) j) (d.deriv i s j) s
  stableS : ∀ i < N, ∀ s ∈ Icc (t i) (t (i+1)),
    stable (coords (d.semi N).u) (rhs S (d.semi N).u) d.domain s (d.μ i)
  upper : ∀ i < N, ∀ s ∈ Icc (t i) (t (i+1)),
    len (rhs S (d.semi N).u s (d.curve i s) - d.deriv i s) ≤ d.ρ i
  regionB : ∀ i < N, d.domain (d.be (i+1))
  stableB : ∀ i < N, stable (coords (d.be N).u) (rhs S (d.be N).u)
    d.domain (t (i+1)) (d.ν i)
  resolvent : ∀ i < N, 0 < 1-dt t i*d.ν i
  massS : ∀ c i, d.massS ≤ (d.semi N).m c i
  massB : ∀ c i, d.massB ≤ (d.be N).m c i
  safeS : continuousRadius t d N < d.massS
  safeB : algebraicRadius S t N d N < d.massB

variable {g : I → EOS} {S : Scheme C F I A} {q : ℝ → State C I A}
    {t : ℕ → ℝ} {v z : ℕ → State C I A} {N : ℕ} {a b : ℝ} {d : Data C I A}
    (tr : Trial g S q t v z N a b) (h : Valid S t N (z 0) d)
    (hq : ∀ x ∈ Icc a b, d.domain (q x))
    (hv : ∀ i, i ≤ N → d.domain (v i))

include tr in
theorem subset {i : ℕ} (hi : i < N) : Icc (t i) (t (i+1)) ⊆ Icc a b := by
  have hm (m n : ℕ) (hmn : m ≤ n) (hn : n ≤ N) : t m ≤ t n := by
    induction n,hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (ih (by omega)).trans (tr.times.2.2 k (by omega)).le
  rw [←tr.times.1,←tr.times.2.1]
  exact Icc_subset_Icc (hm _ _ (Nat.zero_le _) hi.le) (hm _ _ hi le_rfl)

include tr h hq in
theorem semi_bound :
    len (coords (d.semi N).u (q b)-coords (d.semi N).u (d.semi N)) ≤ continuousRadius t d N := by
  let W := (d.semi N).u
  have step (i : ℕ) (hi : i ≤ N) :
      len (coords W (q (t i))-coords W (d.semi i)) ≤ continuousRadius t d i := by
    induction i with
    | zero =>
      rw [continuousRadius,h.initial.1,tr.initial.2,tr.times.1,len_self]
    | succ i ih =>
      have hl := tr.times.2.2 i hi
      have ht := subset tr (i:=i) hi
      have h0 := (len_nonneg _).trans (h.upper i hi _ (left_mem_Icc.mpr hl.le))
      have hu := ih (by omega)
      rw [←h.start i hi] at hu
      have hs := slab (Q:=coords W) (F:=rhs S W) (D:=d.domain) (q:=q) (p:=d.curve i)
        hl.le hu h0 (fun s h' => equation W (tr.semi.ode s (ht h')))
        (h.derivative i hi) (fun s h' => hq s (ht h')) (h.regionS i hi)
        (h.stableS i hi) (h.upper i hi)
      rw [h.finish i hi] at hs
      exact hs
  rw [←tr.times.2.1]
  exact step N le_rfl

include tr h hv in
theorem be_bound :
    len (coords (d.be N).u (v N)-coords (d.be N).u (d.be N)) ≤ algebraicRadius S t N d N := by
  let W := (d.be N).u
  have step (i : ℕ) (hi : i ≤ N) :
      len (coords W (v i)-coords W (d.be i)) ≤ algebraicRadius S t N d i := by
    induction i with
    | zero =>
      rw [algebraicRadius,h.initial.2,tr.initial.2,tr.initial.1,len_self]
    | succ i ih =>
      have hn : 0 ≤ dt t i := sub_nonneg.mpr (tr.times.2.2 i hi).le
      exact implicit_bound hn (h.resolvent i hi) (ih (by omega))
        (hv _ hi) (h.regionB i hi) (h.stableB i hi) (resolved W (tr.complete i hi))
  exact step N le_rfl

include tr h hq hv in
theorem bounds :
    |internal (q b)-internal (d.semi N)| ≤ semiError t N d ∧
    |internal (v N)-internal (d.be N)| ≤ beError S t N d :=
  ⟨estimate (semi_bound tr h hq) h.safeS h.massS,
    estimate (be_bound tr h hv) h.safeB h.massB⟩

section Chord
variable {V : C → ℝ} {x y : State C I A} {θ s : ℝ}

def mix (g : I → EOS) (θ : ℝ) (x y : State C I A) : State C I A :=
  let l := fun c i => (1-θ)*x.m c i
  let r := fun c i => θ*y.m c i
  let m := fun c i => l c i+r c i
  { m := m
    u := fun c i j => (l c i*x.u c i j + r c i*y.u c i j)/m c i
    E := fun c i => (1-θ)*x.E c i+θ*y.E c i
    T := fun c i =>
      (l c i*(g i).cv*x.T c i + r c i*(g i).cv*y.T c i +
       l c i*r c i*(∑ j, (x.u c i j-y.u c i j)^2)/(2*m c i)) / ((g i).cv*m c i) }

omit [Fintype C] [Fintype I] [Fintype A] in
theorem variance {l r : ℝ} (h : 0 < l+r) (u v : ℝ) :
    (l+r)*((l*u+r*v)/(l+r))^2/2 + l*r*(u-v)^2/(2*(l+r)) = l*u^2/2 + r*v^2/2 := by
  field_simp
  ring

omit [Fintype C] [Fintype I] in
theorem physical_mix (hx : Physical g V x) (hy : Physical g V y) (ht : θ ∈ Icc (0:ℝ) 1) :
    Physical g V (mix g θ x y) := by
  have h₀ := ht.1
  have h₁ := sub_nonneg.mpr ht.2
  have pos (c : C) (i : I) : 0 < (1-θ)*x.m c i + θ*y.m c i := by
    rcases h₀.eq_or_lt with h|h
    · rw [←h]
      simpa using hx.mass c i
    exact add_pos_of_nonneg_of_pos (mul_nonneg h₁ (hx.mass c i).le) (mul_pos h (hy.mass c i))
  refine ⟨pos,fun c i => ?_,fun c i => ?_⟩
  · have hu := pos c i
    have hs := (g i).capacity
    have hm := hx.mass c i
    have hn := hy.mass c i
    have hu₀ := hx.temp c i
    have hv₀ := hy.temp c i
    have he : 0 < (1-θ)*x.m c i*(g i).cv*x.T c i + θ*y.m c i*(g i).cv*y.T c i := by
      rcases h₀.eq_or_lt with h|h
      · rw [←h]
        simp only [sub_zero,one_mul,zero_mul,add_zero]
        positivity
      exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    dsimp only [mix]
    exact div_pos (add_pos_of_pos_of_nonneg he (by positivity)) (by positivity)
  let l := (1-θ)*x.m c i
  let r := θ*y.m c i
  have h : 0 < l+r := pos c i
  have hd := mul_pos (g i).capacity h
  have hsq :
      (l+r)*(∑ j, ((l*x.u c i j+r*y.u c i j)/(l+r))^2)/2 +
        l*r*(∑ j, (x.u c i j-y.u c i j)^2)/(2*(l+r)) =
        l*(∑ j, x.u c i j^2)/2 + r*(∑ j, y.u c i j^2)/2 := by
    simp only [mul_sum,Finset.sum_div,←sum_add_distrib]
    exact sum_congr rfl fun j _ => variance h _ _
  have ht' : ((g i).cv*(l+r))*(mix g θ x y).T c i =
      l*(g i).cv*x.T c i + r*(g i).cv*y.T c i +
      l*r*(∑ j, (x.u c i j-y.u c i j)^2)/(2*(l+r)) :=
    mul_div_cancel₀ _ hd.ne'
  have he : (mix g θ x y).E c i =
      l*((g i).cv*x.T c i+(g i).q+(∑ j, x.u c i j^2)/2) +
      r*((g i).cv*y.T c i+(g i).q+(∑ j, y.u c i j^2)/2) + V c*(g i).pInf := by
    simp only [mix,hx.eos,hy.eos,PhaseDrag.sq,l,r]
    ring
  rw [he]
  change _ = (l+r)*((g i).cv*(mix g θ x y).T c i+(g i).q+
    (∑ j, ((l*x.u c i j+r*y.u c i j)/(l+r))^2)/2) + V c*(g i).pInf
  linarith only [ht',hsq]

omit [Fintype C] [Fintype I] in
theorem endpoint {q p : State C I A} (hq' : Physical g V q) (hp : Physical g V p)
    (hm : ∀ c i, q.m c i = p.m c i) (hu : ∀ c i j, q.u c i j = p.u c i j)
    (he : ∀ c i, q.E c i = p.E c i) : q = p := by
  have hm' := funext fun c => funext (hm c)
  have hu' := funext fun c => funext fun i => funext (hu c i)
  have he' := funext fun c => funext (he c)
  have ht' : q.T = p.T := by
    funext c i
    have h := hq'.eos c i
    rw [he',hp.eos,hm',hu'] at h
    have e := mul_left_cancel₀ (hp.mass c i).ne' (add_right_cancel h)
    exact (mul_left_cancel₀ (g i).capacity.ne'
      (add_right_cancel (add_right_cancel e))).symm
  cases p
  cases q
  simp_all only [State.mk.injEq, and_self]

omit [Fintype C] [Fintype I] in
theorem ends (hx : Physical g V x) (hy : Physical g V y) :
    mix g 0 x y = x ∧ mix g 1 x y = y := by
  constructor
  · refine endpoint (physical_mix hx hy (left_mem_Icc.mpr zero_le_one)) hx
      (by intros; simp [mix]) (fun c i j => ?_) (by intros; simp [mix])
    simp [mix,(hx.mass c i).ne']
  refine endpoint (physical_mix hx hy (right_mem_Icc.mpr zero_le_one)) hy
    (by intros; simp [mix]) (fun c i j => ?_) (by intros; simp [mix])
  simp [mix,(hy.mass c i).ne']


omit [Fintype C] [Fintype I] in
theorem mix_coord (W : Shift C I A) (k : Keys C I A)
    (hm : 0 < (mix g θ x y).m k.1.1 k.1.2) :
    coords W (mix g θ x y) k = coords W x k + θ*(coords W y k-coords W x k) := by
  rcases k with ⟨⟨c,i⟩,b⟩
  let q := mix g θ x y
  have h : q.m c i = (1-θ)*x.m c i + θ*y.m c i := rfl
  have p (j : A) : q.m c i*q.u c i j =
      (1-θ)*x.m c i*x.u c i j + θ*y.m c i*y.u c i j := mul_div_cancel₀ _ hm.ne'
  change coords W q ((c,i),b) = _
  rcases b with _|(_|j)
  · simp only [coords,block,h]
    ring
  · have he : q.E c i = (1-θ)*x.E c i + θ*y.E c i := rfl
    have hs :
        ∑ j, (W c i j*(q.m c i*q.u c i j)-W c i j^2/2*q.m c i) =
        (1-θ)*(∑ j, (W c i j*(x.m c i*x.u c i j)-W c i j^2/2*x.m c i)) +
        θ*(∑ j, (W c i j*(y.m c i*y.u c i j)-W c i j^2/2*y.m c i)) := by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [p,h]
      ring
    simp only [coords,block,hs,he]
    ring
  simp only [coords,block]
  rw [p,h]
  ring

omit [Fintype C] [Fintype I] [Fintype A] in
theorem weight (hab : a < b) (hs : s ∈ Icc a b) : (s-a)/(b-a) ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hab.le),
   (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hs.2 a)⟩

omit [Fintype C] [Fintype I] in
theorem interpolate (hx : Physical g V x) (hy : Physical g V y)
    (W : Shift C I A) (hab : a < b) (hs : s ∈ Icc a b) :
    coords W (mix g ((s-a)/(b-a)) x y) = chord a (b-a) (coords W x) (coords W y) s ∧
    ∀ j, HasDerivAt (fun t => coords W (mix g ((t-a)/(b-a)) x y) j)
      (slope (b-a) (coords W x) (coords W y) j) s := by
  have h := physical_mix hx hy (weight hab hs)
  constructor
  · exact funext fun k => mix_coord W k (h.mass k.1.1 k.1.2)
  intro k
  have hc : ContinuousAt (fun t => (mix g ((t-a)/(b-a)) x y).m k.1.1 k.1.2) s := by
    dsimp only [mix]
    fun_prop
  have ho := hc.eventually (lt_mem_nhds (h.mass k.1.1 k.1.2))
  apply (chord_deriv a (b-a) (coords W x) (coords W y) s k).congr_of_eventuallyEq
  exact ho.mono fun _ hp => mix_coord W k hp

end Chord

/-- One computed path suffices. The state and time moduli bound
the variation of the right-hand side on each time slab. The growth
rate may exploit cancellations and can be negative. -/
structure Plan (C I A : Type*) where
  domain : State C I A → Prop
  L : ℕ → ℝ
  T : ℕ → ℝ
  μ : ℕ → ℝ
  mass : ℝ

def fromPath (g : I → EOS) (S : Scheme C F I A) (t : ℕ → ℝ) (N : ℕ)
    (z : ℕ → State C I A) (P : Plan C I A) : Data C I A :=
  let W := (z N).u
  { semi := z
    be := z
    curve := fun i s => mix g ((s-t i)/dt t i) (z i) (z (i+1))
    deriv := fun i _ => slope (dt t i) (coords W (z i)) (coords W (z (i+1)))
    domain := P.domain
    μ := P.μ
    ν := P.μ
    ρ := fun i => budget (coords W) (rhs S W) (t i) (t (i+1)) (z i) (z (i+1)) (P.L i) (P.T i)
    massS := P.mass
    massB := P.mass }

def modulus (S : Scheme C F I A) (W : Shift C I A) (D : State C I A → Prop)
    (a b L T : ℝ) : Prop :=
  ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, ∀ q u, D q → D u →
    len (rhs S W s q-rhs S W r u) ≤ L*len (coords W q-coords W u)+T*|s-r|

theorem growth {D : State C I A → Prop} {W : Shift C I A} {L T s : ℝ}
    (hm : modulus S W D a b L T) (hs : s ∈ Icc a b) :
    stable (coords W) (rhs S W) D s L := by
  refine stable_of_lipschitz fun q u hq hu => ?_
  simpa using hm s hs s hs q u hq hu

structure Checked (g : I → EOS) (S : Scheme C F I A) (t : ℕ → ℝ) (N : ℕ)
    (z : ℕ → State C I A) (P : Plan C I A) : Prop where
  segment : ∀ i < N, ∀ θ ∈ Icc (0:ℝ) 1, P.domain (mix g θ (z i) (z (i+1)))
  state : ∀ i < N, 0 ≤ P.L i
  time : ∀ i < N, 0 ≤ P.T i
  lipschitz : ∀ i < N,
    modulus S (z N).u P.domain (t i) (t (i+1)) (P.L i) (P.T i)
  stability : ∀ i < N, ∀ s ∈ Icc (t i) (t (i+1)),
    stable (coords (z N).u) (rhs S (z N).u) P.domain s (P.μ i)
  resolvent : ∀ i < N, 0 < 1-dt t i*P.μ i
  mass : ∀ c i, P.mass ≤ (z N).m c i
  safeS : continuousRadius t (fromPath g S t N z P) N < P.mass
  safeB : algebraicRadius S t N (fromPath g S t N z P) N < P.mass

variable {P : Plan C I A} (checked : Checked g S t N z P)
include checked in
theorem validate (hz : Path g S t z N) (ht : ∀ i < N, t i < t (i+1)) :
    Valid S t N (z 0) (fromPath g S t N z P) := by
  let W := (z N).u
  have hx (i : ℕ) (hi : i < N) := hz.physical i hi.le
  have hy (i : ℕ) (hi : i < N) := hz.physical (i+1) hi
  have hbe (i : ℕ) (hi : i < N) : P.domain (z (i+1)) := by
    rw [←(ends (hx i hi) (hy i hi)).2]
    exact checked.segment i hi 1 (right_mem_Icc.mpr zero_le_one)
  refine ⟨⟨rfl,rfl⟩,?_,?_,?_,?_,checked.stability,?_,hbe,?_,checked.resolvent,
    checked.mass,checked.mass,checked.safeS,checked.safeB⟩
  · intro i hi
    change mix g ((t i-t i)/dt t i) (z i) (z (i+1)) = z i
    rw [sub_self,zero_div]
    exact (ends (hx i hi) (hy i hi)).1
  · intro i hi
    change mix g (dt t i/dt t i) (z i) (z (i+1)) = z (i+1)
    rw [div_self (show 0 < dt t i from sub_pos.mpr (ht i hi)).ne']
    exact (ends (hx i hi) (hy i hi)).2
  · intro i hi s hs
    exact checked.segment i hi _ (weight (ht i hi) hs)
  · intro i hi s hs
    exact (interpolate (hx i hi) (hy i hi) W (ht i hi) hs).2
  · intro i hi s hs
    have hu := (interpolate (hx i hi) (hy i hi) W (ht i hi) hs).1
    have hl := checked.lipschitz i hi s hs _ (right_mem_Icc.mpr (ht i hi).le) _ _
      (checked.segment i hi _ (weight (ht i hi) hs)) (hbe i hi)
    exact chord_upper (ht i hi) hs (checked.state i hi) (checked.time i hi) hu hl
  intro i hi
  exact checked.stability i hi _ (right_mem_Icc.mpr (ht i hi).le)

include tr checked in
theorem one_path (hc : ∀ x ∈ Icc a b, P.domain (q x)) (hd : ∀ i, i ≤ N → P.domain (v i)) :
    let p := fromPath g S t N z P
    |internal (q b)-internal (z N)| ≤ semiError t N p ∧
    |internal (v N)-internal (z N)| ≤ beError S t N p :=
  by
    have e := bounds tr (validate checked tr.stopped tr.times.2.2) hc hd
    dsimp only [fromPath] at e ⊢
    exact e
end Kasumi.FVTube
#print axioms Kasumi.FVTube.equation
#print axioms Kasumi.FVTube.resolved
#print axioms Kasumi.FVTube.energies
#print axioms Kasumi.FVTube.identity
#print axioms Kasumi.FVTube.linear_abs
#print axioms Kasumi.FVTube.remainder_bound
#print axioms Kasumi.FVTube.enclose
#print axioms Kasumi.FVTube.estimate
#print axioms Kasumi.FVTube.subset
#print axioms Kasumi.FVTube.semi_bound
#print axioms Kasumi.FVTube.be_bound
#print axioms Kasumi.FVTube.bounds
#print axioms Kasumi.FVTube.variance
#print axioms Kasumi.FVTube.physical_mix
#print axioms Kasumi.FVTube.endpoint
#print axioms Kasumi.FVTube.ends
#print axioms Kasumi.FVTube.mix_coord
#print axioms Kasumi.FVTube.weight
#print axioms Kasumi.FVTube.interpolate
#print axioms Kasumi.FVTube.growth
#print axioms Kasumi.FVTube.validate
#print axioms Kasumi.FVTube.one_path
