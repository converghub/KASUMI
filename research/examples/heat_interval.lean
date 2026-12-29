import FreeDichotomy
import FreePolynomial
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/- WP 23 companion. Conditional intervals at arbitrary real times.
R is an energy ceiling minus cumulative heat. An *upper* bound at
the anchor is enough to normalize Jensen weights, in either direction. -/
noncomputable section
namespace Kasumi.Thermal.Free.Observed
open Finset PhaseAffine PhaseDrag
open StiffPhase (EOS)

def den (z : ℝ) := 3 + 2*z + z^2
def fourth (z : ℝ) := 3*(1+z+z^2)^2
def third (z : ℝ) := den z - z^4*(1+2*z) - fourth z

/-- A family of supporting planes at the retention factor z.
Only the chosen plane, not its optimality, must be certified. -/
theorem plane {x z : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hz : 0 ≤ z) :
    third z*(1-x^3) + fourth z*(1-x^4) ≤ den z*(1-x^6) := by
  rw [← sub_nonneg]
  have hx' := hx.1
  have h := sub_nonneg.mpr hx.2
  have hd : 0 < den z := by unfold den; positivity
  rw [show den z*(1-x^6) - (third z*(1-x^3) + fourth z*(1-x^4)) =
    (1-x)*(x-z)^2*(den z*x^3 + den z*(1+2*z)*x^2 +
      (2*z+5*z^2+2*z^3)*x + z^2*(1+2*z)) by unfold third fourth den; ring]
  positivity

structure Envelope (R : ℝ → ℝ) (E : ℝ) : Prop where
  initial : R 0 = E
  pos : ∀ t, 0 ≤ t → 0 < R t
  anti : ∀ {a b}, 0 ≤ a → a ≤ b → R b ≤ R a
  six : ∀ d z : ℝ, 0 < d → 0 ≤ z →
    third z*(E - R (3*d)) + fourth z*(E - R (4*d)) ≤ den z*(E - R (6*d))
  outer : ∀ {a b T r u l : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ T →
    1 ≤ r → (b-a)*r = T-a → R a ≤ u → 0 ≤ l → l ≤ R b →
    u * (l/u)^r ≤ R T

variable {I : Type*} [Fintype I] {p L : I → ℝ} {E : ℝ}

def residual (L p : I → ℝ) (t : ℝ) := ∑ i, p i * Real.exp (-2*L i*t)

theorem extrapolate (hp : ∀ i, 0 ≤ p i) {a b T r u : ℝ}
    (hu : 0 < u) (ha : residual L p a ≤ u) (hr : 1 ≤ r) (ht : (b-a)*r = T-a) :
    (residual L p b/u)^r ≤ residual L p T/u := by
  let w : Option I → ℝ
    | none => 1 - residual L p a / u
    | some i => p i * Real.exp (-2*L i*a) / u
  let x : Option I → ℝ
    | none => 0
    | some i => Real.exp (-2*L i*(b-a))
  have hw : ∀ i, 0 ≤ w i := by
    rintro (_|i)
    · exact sub_nonneg.mpr ((div_le_one hu).mpr ha)
    · exact div_nonneg (mul_nonneg (hp i) (Real.exp_pos _).le) hu.le
  have hs : ∑ i, w i = 1 := by
    simp [Fintype.sum_option,w,residual,sum_div]
  have hx : ∀ i, 0 ≤ x i := by
    rintro (_|i)
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have h := (convexOn_rpow hr).map_sum_le (p:=x) (fun i _ => hw i) hs (fun i _ => hx i)
  have he (i : I) (v : ℝ) :
      p i * Real.exp (-2*L i*a) / u * Real.exp (-2*L i*(v-a)) =
      p i * Real.exp (-2*L i*v) / u := by
    rw [div_mul_eq_mul_div,mul_assoc,← Real.exp_add]
    ring_nf
  have he' (i : I) : Real.exp (-2*L i*(b-a)) ^ r = Real.exp (-2*L i*(T-a)) := by
    rw [← Real.exp_mul,mul_assoc _ (b-a),ht]
  simpa only [Fintype.sum_option,w,x,smul_eq_mul,Real.zero_rpow (show r ≠ 0 by linarith),
    mul_zero,zero_add,he',he,residual,sum_div] using h

theorem exact_mass (hL : ∀ i, 0 ≤ L i) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = E)
    (hE : 0 < E) : Envelope (residual L p) E := by
  have hpos (t : ℝ) : 0 < residual L p t := by
    obtain ⟨i,hi⟩ : ∃ i, 0 < p i := by
      by_contra! hn
      exact (not_le.mpr hE) (hs.symm.trans_le (sum_nonpos fun i _ => hn i))
    exact sum_pos' (fun j _ => mul_nonneg (hp j) (Real.exp_pos _).le)
      ⟨i,mem_univ _,mul_pos hi (Real.exp_pos _)⟩
  refine ⟨by simp [residual,hs],fun t _ => hpos t,?_,?_,?_⟩
  · intro a b _ hab
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hab (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hL i)))) (hp i)
  · intro d z hd hz
    have he (n : ℕ) : E - residual L p (n*d) =
        ∑ i, p i * (1 - Real.exp (-2*L i*d)^n) := by
      rw [←hs,residual,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by
        rw [← Real.exp_nat_mul,show -2 * L i * (n*d) = (n:ℝ)*(-2*L i*d) by ring]
        ring
    have h3 := he 3
    have h4 := he 4
    have h6 := he 6
    norm_num only [Nat.cast_ofNat] at h3 h4 h6
    rw [h3,h4,h6,mul_sum,mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hx : Real.exp (-2*L i*d) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hL i)) hd.le)⟩
    linarith only [mul_le_mul_of_nonneg_left (plane hx hz) (hp i)]
  intro a b T r u l _ _ _ hr ht ha hl hb
  have hu := (hpos a).trans_le ha
  rw [mul_comm,← le_div_iff₀ hu]
  exact (Real.rpow_le_rpow (div_nonneg hl hu.le) (div_le_div_of_nonneg_right hb hu.le)
    (by linarith : 0 ≤ r)).trans (extrapolate hp hu ha hr ht)

theorem from_signal {Q : ℝ → ℝ} (hL : ∀ i, 0 ≤ L i) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i ≤ E) (hE : 0 < E) (hq : ∀ t, 0 ≤ t → Q t = signal L p t) :
    Envelope (fun t => E - Q t) E := by
  let u : Option I → ℝ := fun i => i.elim 0 L
  let w : Option I → ℝ := fun i => i.elim (E - ∑ j, p j) p
  have hu : ∀ i, 0 ≤ u i := by rintro (_|i); exact le_rfl; exact hL i
  have hw : ∀ i, 0 ≤ w i := by rintro (_|i); exact sub_nonneg.mpr hs; exact hp i
  have h := exact_mass hu hw (by simp [w,Fintype.sum_option]) hE
  have he (t) (ht : 0 ≤ t) : E - Q t = residual u w t := by
    simp [hq t ht,residual,u,w,signal,dot,Fintype.sum_option,response,mul_sub,sum_sub_distrib]
    ring
  constructor
  · exact (he 0 le_rfl).trans h.initial
  · intro t ht
    exact (h.pos t ht).trans_eq (he t ht).symm
  · intro a b ha hab
    rw [he b (ha.trans hab),he a ha]
    exact h.anti ha hab
  · intro d z hd hz
    rw [he _ (by positivity),he _ (by positivity),he _ (by positivity)]
    exact h.six d z hd hz
  intro a b T r v l ha hb hT hr ht hv hl hl'
  rw [he a ha] at hv
  rw [he b hb] at hl'
  rw [he T hT]
  exact h.outer ha hb hT hr ht hv hl hl'

/-- Interpolation between two upper bounds, with no positive lower bound
on any rate and no rationality assumptions on the times. -/
theorem interpolate {R : ℝ → ℝ} (h : Envelope R E) {a b T q u w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 ≤ T) (hq : 0 < q) (hq' : q ≤ 1)
    (ht : (b-a)*q = T-a) (hu : R a ≤ u) (hw : R b ≤ w) :
    R T ≤ u * (w/u)^q := by
  have hp := (h.pos _ ha).trans_le hu
  have hr : 1 ≤ q⁻¹ := (one_le_inv₀ hq).mpr hq'
  have he : (T-a)*q⁻¹ = b-a := by rw [←ht,mul_inv_cancel_right₀ hq.ne']
  have hm := (h.outer ha hT hb hr he hu (h.pos _ hT).le le_rfl).trans hw
  rw [mul_comm,← le_div_iff₀ hp] at hm
  rw [mul_comm,← div_le_iff₀ hp]
  have hnn := div_nonneg (h.pos _ hT).le hp.le
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hm hq.le
  rwa [Real.rpow_inv_rpow hnn hq.ne'] at hh

/-- Intersect any two finite lists of valid residual bounds. They may have
different lengths, and include outward rounding margins. -/
theorem interval {J K : Type*} [Fintype J] [Nonempty J] [Fintype K] [Nonempty K]
    {Q : ℝ} {lo : J → ℝ} {hi : K → ℝ} (hl : ∀ i, lo i ≤ E-Q) (hh : ∀ i, E-Q ≤ hi i) :
    let l := univ.sup' univ_nonempty lo
    let u := univ.inf' univ_nonempty hi
    l ≤ u ∧ |Q - (E - (l+u)/2)| ≤ (u-l)/2 := by
  have h₁ := Finset.sup'_le univ_nonempty lo (fun i _ => hl i)
  have h₂ := Finset.le_inf' univ_nonempty hi (fun i _ => hh i)
  exact ⟨h₁.trans h₂,abs_le.mpr ⟨by linarith,by linarith⟩⟩

variable {P V : Type*} [Fintype P] {k : P → P → ℝ}

/-- The same two-time bounds apply to the integrated network heating. -/
theorem network [Fintype V] {m : P → ℝ} {v : ℝ → P → V → ℝ}
    (hk : Law k) (hm : ∀ i, 0 < m i) (hv : Operator.MassFlow k m v)
    (hE : 0 < E) (hb : PhaseODE.kinetic m (v 0) ≤ E) :
    Envelope (fun t => E - (∫ s in (0:ℝ)..t, ∑ i, heat (v s) k i)) E := by
  obtain ⟨L,hl,hv'⟩ := Operator.mass_spectral hk hm
  obtain ⟨p,hp,hp',hs⟩ := hv' v hv
  exact from_signal hl hp (hp'.trans_le hb) hE hs

/-- The graph, phase count and all rates can be unknown to the observer. -/
theorem shear {g : P → EOS} {u : Fluid P} {z : ℝ → P → ℝ} {B : ℝ}
    (hk : Law k) (hu : PDE g k u) (hl : Layout B z u) (hE : 0 < E)
    (hb : transverse (z 0) ≤ E) (x : Continuum.X) :
    Envelope (fun t => E - cumulative k u x t) E := by
  have hz := forced hu hl
  let v := fun s i (_ : Unit) => z s i
  have hv : Operator.Flow k v := fun s hs i _ => hz s hs i
  have hs (s) : Operator.kinetic (v s) = transverse (z s) := by
    simp [Operator.kinetic,v,PhaseDrag.sq,transverse,sum_div]
  obtain ⟨L,hL,hs'⟩ := Operator.spectral hk (A:=Unit)
  obtain ⟨p,hp,hw,he⟩ := hs' v hv
  rw [hs] at hw
  refine from_signal hL hp (hw.trans_le hb) hE fun s h₁ => ?_
  rw [drops hk hl hz x h₁,← he s h₁,hs,hs]


/-- For every positive scale d and ceiling E, the two exact observations
give the reported rational interval without knowing a rate. -/
theorem forecast {Q : ℝ → ℝ} {d : ℝ} (hE : 0 < E) (hd : 0 < d)
    (h : Envelope (fun t => E - Q t) E)
    (h₃ : Q (3*d) = E/2) (h₄ : Q (4*d) = 51*E/100) :
    513953237*E/10^9 ≤ Q (6*d) ∧ Q (6*d) ≤ 529404000*E/10^9 ∧
    |Q (6*d) - 1043357237*E/(2*10^9)| ≤ 15450763*E/(2*10^9) := by
  have hi := h.outer (a:=3*d) (b:=4*d) (T:=6*d) (r:=3) (u:=E/2) (l:=49*E/100)
    (by positivity) (by positivity) (by positivity) (by norm_num) (by ring)
    (by linarith) (by positivity) (by linarith)
  rw [show 49*E/100/(E/2) = 49/50 by field_simp; ring,
      show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hi
  have lo := h.six d (30332/100000) hd (by norm_num)
  norm_num [third,fourth,den,h₃,h₄] at lo
  refine ⟨?_,?_,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith

/-- An upper certificate on the very class containing the twins below.
The bound also follows from `shear` without any prescribed design. -/
theorem physical_forecast {d M : ℝ} {k' : Graph I} {g : Phase I → EOS}
    {u : Fluid (Phase I)} (hd : 0 < d) (hk : Design L k') (hu : Trial g M k' u)
    (x : Continuum.X) (h₃ : cumulative k' u x (3*d) = 1/2) (h₄ : cumulative k' u x (4*d) = 51/100) :
    |cumulative k' u x (6*d) - 1043357237/(2*10^9)| ≤ 15450763/(2*10^9) := by
  obtain ⟨p,hp,hq⟩ := representation hk hu
  have h := from_signal (fun i => (hk.positive i).le) hp.1 hp.2.le zero_lt_one (hq x)
  simpa using (forecast zero_lt_one hd h h₃ (by simpa using h₄)).2.2

/-- Two weight vectors are obtained by solving the three moment equations
of orders 0, 3 and 4. The unused node on each side has weight zero. -/
def nodes : Fin 4 → ℝ := ![1/1024,12132817/40000000,49/50,4294967295/4294967296]

def rates (d : ℝ) (i : Fin 4) := -Real.log (nodes i)/(2*d)

def weightsAt (j : Fin 4) : Fin 4 → ℝ :=
  let a := nodes 0
  let b := nodes j
  let c := nodes 3
  let D := (a^3-c^3)*(b^4-c^4) - (a^4-c^4)*(b^3-c^3)
  let u := ((1/2-c^3)*(b^4-c^4) - (49/100-c^4)*(b^3-c^3)) / D
  let v := ((49/100-c^4)*(a^3-c^3) - (1/2-c^3)*(a^4-c^4)) / D
  ![u, if j = 1 then v else 0, if j = 2 then v else 0, 1-u-v]

theorem two_records {d : ℝ} (hd : 0 < d) :
    let A := signal (rates d) (weightsAt 2)
    let B := signal (rates d) (weightsAt 1)
    Prob (weightsAt 2) ∧ Prob (weightsAt 1) ∧
    A (3*d) = 1/2 ∧ B (3*d) = 1/2 ∧ A (4*d) = 51/100 ∧ B (4*d) = 51/100 ∧
    15450761/10^9 < A (6*d) - B (6*d) := by
  have hnode (i) : 0 < nodes i := by fin_cases i <;> norm_num [nodes]
  have step (i) : Real.exp (-2*rates d i*d) = nodes i := by
    rw [show -2*rates d i*d = Real.log (nodes i) by unfold rates; field_simp; ring,
      Real.exp_log (hnode i)]
  have eval (j : Fin 4) (n : ℕ) :
      signal (rates d) (weightsAt j) (n*d) =
        ∑ i, weightsAt j i * (1 - nodes i ^ n) := by
    simp only [signal,dot,powers,step]
  have h3 := fun j => eval j 3
  have h4 := fun j => eval j 4
  have h6 := fun j => eval j 6
  norm_num only [Nat.cast_ofNat] at h3 h4 h6
  have h12 : (1:Fin 4) ≠ 2 := by decide
  have h2 : nodes 2 = 49/50 := rfl
  have h3' : nodes 3 = 4294967295/4294967296 := rfl
  have hp (j : Fin 4) (hj : j = 1 ∨ j = 2) : Prob (weightsAt j) := by
    constructor
    · intro i
      rcases hj with rfl|rfl <;> fin_cases i <;> simp only [weightsAt,h2,h3'] <;>
        norm_num [nodes,h12,Ne.symm h12]
    · rcases hj with rfl|rfl <;> simp only [weightsAt,h2,h3'] <;>
        norm_num [Fin.sum_univ_succ,nodes,h12,Ne.symm h12]
  refine ⟨hp 2 (.inr rfl),hp 1 (.inl rfl),?_⟩
  simp only [h3,h4,h6]
  simp only [weightsAt,h2,h3']
  norm_num [Fin.sum_univ_succ,nodes,h12,Ne.symm h12]

/-- Same 65-phase graph, same side record, same heat at 3d and 4d.
The gap defeats any point prediction with error ≤ 0.0077253805. -/
theorem physical_lower {d : ℝ} (hd : 0 < d) :
    ∃ k, Design (rates d) k ∧ ∀ (g : Phase (Fin 4) → EOS) (M : ℝ),
      (∀ i, (g i).cv = 1) → 0 ≤ M →
      ∃ u v, SparseFlow 4 (rates d) g M k u ∧ SparseFlow 4 (rates d) g M k v ∧
        read g u = read g v ∧ ∀ x,
          cumulative k u x (3*d) = 1/2 ∧ cumulative k v x (3*d) = 1/2 ∧
          cumulative k u x (4*d) = 51/100 ∧ cumulative k v x (4*d) = 51/100 ∧
          ∀ y : ℝ, 15450761/(2*10^9) < max
            |cumulative k u x (6*d) - y| |cumulative k v x (6*d) - y| := by
  have hpos (i) : nodes i ∈ Set.Ioo (0:ℝ) 1 := by fin_cases i <;> norm_num [nodes]
  have hL (i) : 0 < rates d i :=
    div_pos (neg_pos.mpr (Real.log_neg (hpos i).1 (hpos i).2)) (by positivity)
  obtain ⟨k,hk⟩ := design (rates d) hL
  refine ⟨k,hk,fun g M hc hM => ?_⟩
  obtain ⟨hp,hq,hA,hB,hC,hD,hgap⟩ := two_records hd
  have H {p : Fin 4 → ℝ} (h : Prob p) :
      Sparse 4 (Set.range (rates d)) (signal (rates d) p) :=
    ⟨rates d,p,fun i => ⟨i,rfl⟩,h,fun _ _ => rfl⟩
  obtain ⟨u,v,hu,hv,hr,h⟩ := sparse_twins hk hc hM (H hp) (H hq)
  refine ⟨u,v,hu,hv,hr,fun x => ?_⟩
  have h3 := h x (3*d) (by positivity)
  have h4 := h x (4*d) (by positivity)
  have h6 := h x (6*d) (by positivity)
  rw [h3.1,h3.2,h4.1,h4.2,h6.1,h6.2]
  refine ⟨hA,hB,hC,hD,fun y => ?_⟩
  by_contra! he
  rw [max_le_iff,abs_le,abs_le] at he
  linarith only [hgap,he.1.2,he.2.1]


open MeasureTheory

/-- A tangent lower bound. Unlike a direct reweighting of the measure,
this needs no moment of the rates even for backward extrapolation. -/
theorem tangent {A B C c r : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 < c)
    (hr : 1 ≤ r) (h : A * (B/A)^r ≤ C) :
    (1-r)*A + (r/c)*B ≤ C / c^r := by
  have hn := div_nonneg hB hA.le
  have hh := one_add_mul_self_le_rpow_one_add
    (s:=B/A/c-1) (by linarith [div_nonneg hn hc.le]) hr
  rw [show 1+(B/A/c-1) = B/A/c by ring,Real.div_rpow hn hc.le] at hh
  calc
    _ = A * (1+r*(B/A/c-1)) := by field_simp; ring
    _ ≤ A*((B/A)^r/c^r) := mul_le_mul_of_nonneg_left hh hA.le
    _ ≤ C/c^r := by
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right h (Real.rpow_nonneg hc.le r)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Fixed nonnegative aggregation preserves all the inequalities. The
underlying spectra, graphs and energy budgets may depend on the sample.
No independence, probability normalization or common phase count. -/
theorem aggregate {R : X → ℝ → ℝ} {cap : X → ℝ} (hm : μ ≠ 0)
    (h : ∀ᵐ x ∂μ, Envelope (R x) (cap x)) (he : Integrable cap μ)
    (hs : ∀ t, 0 ≤ t → AEStronglyMeasurable (fun x => R x t) μ) :
    Envelope (fun t => ∫ x, R x t ∂μ) (∫ x, cap x ∂μ) := by
  have hi (t) (ht : 0 ≤ t) : Integrable (fun x => R x t) μ := by
    apply he.mono' (hs t ht)
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs,abs_of_pos (hx.pos t ht)]
    exact (hx.anti le_rfl ht).trans_eq hx.initial
  have hp (t) (ht : 0 ≤ t) : 0 < ∫ x, R x t ∂μ := by
    have hn : 0 ≤ᵐ[μ] (fun x => R x t) := h.mono fun _ hx => (hx.pos t ht).le
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
    intro hz
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hn (hi _ ht)).mp hz.symm
    haveI := ae_neBot.mpr hm
    obtain ⟨x,hx,hz'⟩ := (h.and hzero).exists
    exact (hx.pos _ ht).ne' hz'
  refine ⟨integral_congr_ae (h.mono fun _ hx => hx.initial),hp,?_,?_,?_⟩
  · intro a b ha hab
    exact integral_mono_ae (hi b (ha.trans hab)) (hi a ha) (h.mono fun _ hx => hx.anti ha hab)
  · intro d z hd hz
    have h3 := he.sub (hi (3*d) (by positivity))
    have h4 := he.sub (hi (4*d) (by positivity))
    have h6 := he.sub (hi (6*d) (by positivity))
    have h₁ := h3.const_mul (third z)
    have h₂ := h4.const_mul (fourth z)
    have h₃ := h6.const_mul (den z)
    have hb := integral_mono_ae (h₁.add h₂) h₃ (h.mono fun _ hx => hx.six d z hd hz)
    simp only [Pi.add_apply] at hb
    rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,integral_const_mul] at hb
    simp only [Pi.sub_apply] at hb
    rw [integral_sub he (hi (3*d) (by positivity)),integral_sub he (hi (4*d) (by positivity)),
      integral_sub he (hi (6*d) (by positivity))] at hb
    exact hb
  intro a b T r u l ha hb hT hr ht hu hl hl'
  have hu' := (hp a ha).trans_le hu
  rcases hl.eq_or_lt with h0|hpos
  · rw [←h0,zero_div,Real.zero_rpow (show r ≠ 0 by linarith),mul_zero]
    exact (hp T hT).le
  let c := l/u
  have hc : 0 < c := div_pos hpos hu'
  have h₁ := (hi a ha).const_mul (1-r)
  have h₂ := (hi b hb).const_mul (r/c)
  have htang := integral_mono_ae (h₁.add h₂) ((hi T hT).div_const (c^r))
    (h.mono fun _ hx => tangent (hx.pos a ha) (hx.pos b hb).le hc hr
      (hx.outer ha hb hT hr ht le_rfl (hx.pos b hb).le le_rfl))
  simp only [Pi.add_apply] at htang
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,integral_div] at htang
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hc r)).mp
  refine le_trans ?_ htang
  conv_lhs => rw [show u = (1-r)*u + (r/c)*l by unfold c; field_simp; ring]
  exact add_le_add
    (mul_le_mul_of_nonpos_left hu (sub_nonpos.mpr hr))
    (mul_le_mul_of_nonneg_left hl' (div_nonneg (by linarith) hc.le))

/-- Each point of a finite measure space may carry its own rate.
For a single mode, R(t) is exactly its survival factor. -/
theorem spectrum [IsFiniteMeasure μ] (hm : μ ≠ 0) {rate : X → ℝ}
    (hs : Measurable rate) (hl : ∀ x, 0 ≤ rate x) :
    Envelope (fun t => ∫ x, Real.exp (-2*rate x*t) ∂μ) (μ.real Set.univ) ∧
    ∀ t : ℝ, 0 ≤ t →
      (∫ x, Real.exp (-2*rate x*t) ∂μ) =
        μ.real Set.univ - ∫ x, response (rate x) t ∂μ := by
  have hc := integrable_const (μ:=μ) (1 : ℝ)
  constructor
  · have h (x) : Envelope (fun t => Real.exp (-2*rate x*t)) 1 := by
      rw [show (fun t => Real.exp (-2*rate x*t)) =
        residual (fun _ : Unit => rate x) (fun _ => 1) by funext t; simp [residual]]
      exact exact_mass (L:=fun _ : Unit => rate x) (p:=fun _ => 1)
        (fun _ => hl x) (fun _ => zero_le_one) (by simp) zero_lt_one
    have hi (t : ℝ) : Measurable (fun x => Real.exp (-2*rate x*t)) :=
      ((measurable_const.mul hs).mul measurable_const).exp
    simpa using aggregate (R:=fun x t => Real.exp (-2*rate x*t)) hm
      (Filter.Eventually.of_forall h) hc (fun t _ => (hi t).aestronglyMeasurable)
  intro t ht
  have he := integral_sub hc (integrable_response μ hs hl ht)
  simpa [response] using he

/-- Data fixed at every position. A predictor may specialize to the
graph and all constitutive parameters, and use the entire side record.
It must cover every realized trial there with these two heat readings. -/
def attainable (d M : ℝ) : Set ℝ :=
  {r | ∀ (K : Type) [Fintype K] (g : Phase K → EOS) (k : Graph K), Law k →
    ∃ R : Readout K → ℝ, ∀ u, Realized g M k u →
      (∀ x, cumulative k u x (3*d) = 1/2 ∧ cumulative k u x (4*d) = 51/100) →
      ∀ x, |cumulative k u x (6*d) - R (read g u)| ≤ r}

/-- The infimum over all achievable radii, rather than just a strict
inequality for each competing predictor. The same pair works for all. -/
theorem conditional_radius {d M : ℝ} (hd : 0 < d) (hm : 0 ≤ M) :
    15450761/(2*10^9) < sInf (attainable d M) ∧
    sInf (attainable d M) ≤ 15450763/(2*10^9) := by
  have up : (15450763/(2*10^9)) ∈ attainable d M := by
    intro K _ g k hk
    refine ⟨fun _ => 1043357237/(2*10^9),fun u hu hq x => ?_⟩
    obtain ⟨hp,z,a,c,hl,hz,hw⟩ := hu.1
    have h := shear hk hp hl zero_lt_one (by rw [hz,superpose,hw.2]) x
    simpa using (forecast zero_lt_one hd h (hq x).1 (by simpa using (hq x).2)).2.2
  obtain ⟨k,hk,h⟩ := physical_lower hd
  let g : Phase (Fin 4) → EOS := fun _ => ⟨2,0,0,1,by norm_num,le_rfl,zero_lt_one⟩
  obtain ⟨u,v,hu,hv,he,hs⟩ := h g M (fun _ => rfl) hm
  let A := cumulative k u 0 (6*d)
  let B := cumulative k v 0 (6*d)
  let mid := (A+B)/2
  have lo : ∀ r ∈ attainable d M, max |A-mid| |B-mid| ≤ r := by
    intro r hr
    obtain ⟨R,hR⟩ := hr (Fin 4) g k hk.law
    have h₁ := hR u hu.1 (fun x => ⟨(hs x).1,(hs x).2.2.1⟩) 0
    have h₂ := hR v hv.1 (fun x => ⟨(hs x).2.1,(hs x).2.2.2.1⟩) 0
    rw [he,abs_le] at h₁
    rw [abs_le] at h₂
    unfold mid A B
    exact max_le (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
  refine ⟨lt_of_lt_of_le ((hs 0).2.2.2.2 mid) (le_csInf ⟨_,up⟩ lo),?_⟩
  exact csInf_le ⟨_,lo⟩ up

end Kasumi.Thermal.Free.Observed
end

#print axioms Kasumi.Thermal.Free.Observed.plane
#print axioms Kasumi.Thermal.Free.Observed.extrapolate
#print axioms Kasumi.Thermal.Free.Observed.exact_mass
#print axioms Kasumi.Thermal.Free.Observed.from_signal
#print axioms Kasumi.Thermal.Free.Observed.interpolate
#print axioms Kasumi.Thermal.Free.Observed.interval
#print axioms Kasumi.Thermal.Free.Observed.network
#print axioms Kasumi.Thermal.Free.Observed.shear
#print axioms Kasumi.Thermal.Free.Observed.forecast
#print axioms Kasumi.Thermal.Free.Observed.physical_forecast
#print axioms Kasumi.Thermal.Free.Observed.two_records
#print axioms Kasumi.Thermal.Free.Observed.physical_lower
#print axioms Kasumi.Thermal.Free.Observed.tangent
#print axioms Kasumi.Thermal.Free.Observed.aggregate
#print axioms Kasumi.Thermal.Free.Observed.spectrum
#print axioms Kasumi.Thermal.Free.Observed.conditional_radius

def main : IO Unit := do
  IO.println "The inequalities survive fixed nonnegative aggregation and continuous rate spectra."
  IO.println "Jensen bounds for interpolation and extrapolation in both directions."
  IO.println "The midpoint error is at most half the width of the residual intersection."
  IO.println "Given exact heat 0.50 and 0.51 at 3d and 4d, the 6d optimal radius for the trial class lies in (0.0077253805, 0.0077253815]."
