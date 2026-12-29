import FreeDichotomy

/- WP 23. Arbitrarily sparse sets of admissible rates.
It suffices that zero be approached from the right, with no assumption
of a common spacing, a positive interval or an upper or lower density. -/
noncomputable section
namespace Kasumi.Thermal.Free.Thin
open PhaseAffine Finset Filter Topology
open StiffPhase (EOS)

variable {D : Set ℝ} {J : Type*} [Fintype J] {r : ℝ} {t ε : J → ℝ} {s m : ℕ}

/-- Any affine prediction based on these readings is continuous at zero. -/
def estimate (A : J → ℝ → ℝ) (a : ℝ) (b : J → ℝ) (x : ℝ) :=
  a + ∑ j, b j * A j x

theorem estimated {A : J → ℝ → ℝ} (ha : ∀ j, ContinuousAt (A j) 0) (a : ℝ) (b : J → ℝ) :
    ContinuousAt (estimate A a b) 0 :=
  tendsto_const_nhds.add (tendsto_finset_sum (f:=fun j x => b j * A j x) univ
    fun j _ => tendsto_const_nhds.mul (ha j))

/-- First finite test. Insert zero as a temporary point and pin a finite
set of positive rates where a step of height one cannot be approximated. -/
theorem anchors (hD : ∀ l ∈ D, 0 < l) (h₀ : (0:ℝ) ∈ closure D)
    {A : J → ℝ → ℝ} (ha : ∀ j, ContinuousAt (A j) 0) (hr : 0 ≤ r) (hr' : r < 1/2) :
    ∃ z : Budget J → ℝ, (∀ i, z i = 0 ∨ z i ∈ D) ∧
      ∀ a b, |0 - estimate A a b 0| ≤ r →
        ¬ ∀ i, z i ∈ D → |1 - estimate A a b (z i)| ≤ r := by
  let U := insert (0:ℝ) D
  let B := fun j (l : U) => A j l
  let f := fun l : U => jump l
  have hbad : ¬ Dual B 0 f r := by
    rintro ⟨a,b,h⟩
    have hz : |0 - estimate A a b 0| ≤ r := by
      simpa [estimate,f,B,jump] using h ⟨0,Set.mem_insert _ _⟩
    have hnear : ∃ᶠ l in 𝓝 (0:ℝ), |1 - estimate A a b l| ≤ r := by
      refine (mem_closure_iff_frequently.mp h₀).mono fun l hl => ?_
      simpa [estimate,f,B,jump,(hD l hl).ne'] using h ⟨l,Set.mem_insert_of_mem _ hl⟩
    have hlim : |1 - estimate A a b 0| ≤ r :=
      isClosed_Iic.mem_of_frequently_of_tendsto hnear
        (continuousAt_const.sub (estimated ha a b)).abs
    linarith [(abs_le.mp hz).1,(abs_le.mp hlim).2]
  obtain ⟨z,p,q,hp,hq,he,hd⟩ := obstruction (fun _ => le_rfl) hr hbad
  refine ⟨fun i => z i,fun i => (z i).property,fun a b hz h => ?_⟩
  have hc : Dual (fun j i => B j (z i)) 0 (f ∘ z) r := by
    refine ⟨a,b,fun i => ?_⟩
    have hi : (z i).val = 0 ∨ (z i).val ∈ D := (z i).property
    rcases hi with h0|hi
    · simpa [estimate,B,f,h0,jump] using hz
    · simpa [estimate,B,f,jump,(hD _ hi).ne'] using h i hi
  exact (not_le.mpr hd) (certificate_bound hc p q hp hq he)

theorem monotone_response {l : ℝ} (hl : 0 < l) : Monotone (response l) := by
  intro a b hab
  exact sub_le_sub_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hab (by linarith : -2*l ≤ 0))) _

theorem expectation {I : Type*} [Fintype I] {p f g : I → ℝ} {d : ℝ}
    (hp : Prob p) (h : ∀ i, |f i-g i| ≤ d) : |dot p f - dot p g| ≤ d := by
  have h' := cluster_mixture (y:=0) (v:=fun i => f i-g i) hp
    (fun i => by simpa only [zero_sub,abs_neg] using h i)
  simpa only [zero_sub,abs_neg,dot,mul_sub,sum_sub_distrib] using h'

/-- Second finite test. Keep the fast anchors and *all* allowed modes
still near zero heat at H. Any certificate for their labels must extend
to the missing zero by continuity. Each label approximates its heat
uniformly throughout the window, so one pair works for all targets. -/
theorem window (hD : ∀ l ∈ D, 0 < l) (h₀ : (0:ℝ) ∈ closure D)
    {A : J → ℝ → ℝ} (ha : ∀ j, ContinuousAt (A j) 0) (hr : 0 ≤ r) (hr' : r < 1/2) :
    ∃ S : ℝ, 0 < S ∧ ∀ H : ℝ, S ≤ H →
      ∃ L p q : Budget J → ℝ, (∀ i, L i ∈ D) ∧ Prob p ∧ Prob q ∧
        (∀ j, dot p (A j ∘ L) = dot q (A j ∘ L)) ∧
        ∀ T ∈ Set.Icc S H, 2*r < |signal L p T - signal L q T| := by
  obtain ⟨v,hv,hv'⟩ := exists_between hr'
  let d := v-r
  have hd : 0 < d := sub_pos.mpr hv
  obtain ⟨z,hz,hno⟩ := anchors hD h₀ ha (hr.trans hv.le) hv'
  have hlarge (i) : ∀ᶠ T : ℝ in atTop, z i ∈ D → 1-d ≤ response (z i) T := by
    by_cases hi : z i ∈ D
    · have h := late_mode (hD _ hi).le
      rw [jump,if_neg (hD _ hi).ne'] at h
      exact (h.eventually_const_lt (show 1-d < 1 by linarith)).mono fun _ ht _ => ht.le
    simp [hi]
  obtain ⟨S,hS⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    (eventually_all.mpr hlarge))
  have hs := hS S le_rfl
  refine ⟨S,hs.1,fun H hH => ?_⟩
  let U := {p : ℝ × ℝ | p.1 ∈ D ∧
    ((p.2 = 1 ∧ 1-d ≤ response p.1 S) ∨ (p.2 = 0 ∧ response p.1 H ≤ d))}
  let B := fun j (p : U) => A j p.val.1
  let f := fun p : U => p.val.2
  have hbad : ¬ Dual B 0 f v := by
    rintro ⟨a,b,h⟩
    have hc : Continuous (fun l => response l H) := by unfold response; fun_prop
    have hnear : ∃ᶠ l in 𝓝 (0:ℝ), |0 - estimate A a b l| ≤ v := by
      have hw := hc.continuousAt.eventually_lt continuousAt_const
        (show response 0 H < d by simpa [response] using hd)
      refine ((mem_closure_iff_frequently.mp h₀).and_eventually hw).mono fun l hl => ?_
      simpa [estimate,f,B] using h ⟨(l,0),hl.1,Or.inr ⟨rfl,hl.2.le⟩⟩
    have hz' : |0 - estimate A a b 0| ≤ v :=
      isClosed_Iic.mem_of_frequently_of_tendsto hnear
        (continuousAt_const.sub (estimated ha a b)).abs
    refine hno a b hz' fun i hi => ?_
    simpa [estimate,f,B] using h ⟨(z i,1),hi,Or.inl ⟨rfl,hs.2 i hi⟩⟩
  obtain ⟨w,p,q,hp,hq,he,hgap⟩ := obstruction (fun _ => le_rfl) (hr.trans hv.le) hbad
  let L := fun i => (w i).val.1
  refine ⟨L,p,q,fun i => (w i).property.1,hp,hq,fun j => ?_,fun T hT => ?_⟩
  · exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [Pi.zero_apply,mul_zero] using he j))
  let g := fun i => response (L i) T
  have hclose (i) : |(f ∘ w) i - g i| ≤ d := by
    have hmon := monotone_response (hD _ (w i).property.1)
    have hhi : response (L i) T ≤ 1 := sub_le_self _ (Real.exp_pos _).le
    have hlo : 0 ≤ response (L i) T := (response_zero _).symm.trans_le
      (hmon (hs.1.le.trans hT.1))
    change |(w i).val.2 - response (w i).val.1 T| ≤ d
    rcases (w i).property.2 with ⟨hf,h₁⟩|⟨hf,h₂⟩
    · rw [hf,abs_of_nonneg (sub_nonneg.mpr hhi)]
      exact sub_le_comm.mp (h₁.trans (hmon hT.1))
    · rw [hf,zero_sub,abs_neg,abs_of_nonneg hlo]
      exact (hmon hT.2).trans h₂
  have h₁ := abs_le.mp (expectation hp hclose)
  have h₂ := abs_le.mp (expectation hq hclose)
  change 2*r < |dot p g - dot q g|
  by_contra! h
  have h' := abs_le.mp h
  exact (not_le.mpr hgap) (abs_le.mpr ⟨by unfold d at *; linarith,by unfold d at *; linarith⟩)

def Slow (D : Set ℝ) := (0:ℝ) ∈ closure (D ∩ Set.Ioi 0)

theorem infinite_of_slow (h : Slow D) : D.Infinite := by
  intro hf
  have hz := (hf.inter_of_left (Set.Ioi (0:ℝ))).isClosed.closure_eq
  unfold Slow at h
  rw [hz] at h
  exact (lt_irrefl (0:ℝ)) h.2

theorem cutoff {d : ℝ} (h : Slow D) (hd : 0 < d) :
    (0:ℝ) ∈ closure (D ∩ Set.Ioo 0 d) := by
  exact ((mem_closure_iff_frequently.mp h).and_eventually (gt_mem_nhds hd)).mono
    (fun _ hl => ⟨hl.1.1,hl.1.2,hl.2⟩) |>.mem_closure

variable {I : Type*} [Fintype I] {L p q : I → ℝ} {S H : ℝ}

/-- Preserve membership even when padding a catalogue with repeated labels. -/
theorem order_cover (hD : D.Infinite) (hL : ∀ i, L i ∈ D)
    (hi : Fintype.card I ≤ m+2) :
    ∃ A : Fin (m+2) → ℝ, (∀ i, A i ∈ D) ∧ StrictMono A ∧
      ∃ e : I → Fin (m+2), A ∘ e = L := by
  classical
  letI : Infinite D := hD.to_subtype
  let z := fun i => (⟨L i,hL i⟩ : D)
  obtain ⟨F,hF,hc⟩ := Infinite.exists_superset_card_eq (univ.image z) (m+2)
    (card_image_le.trans (by simpa using hi))
  let a := F.orderEmbOfFin hc
  have h (i) : z i ∈ Set.range a := by
    rw [range_orderEmbOfFin]
    exact hF (mem_image_of_mem z (mem_univ i))
  choose e he using h
  exact ⟨fun i => (a i).val,fun i => (a i).property,fun _ _ h => a.strictMono h,
    e,funext fun i => congrArg Subtype.val (he i)⟩

/-- Replace the two laws by sparse extremizers without shrinking any
of their gaps. The catalogue may require padding for repeated rates. -/
theorem sparse_window (hD : D.Infinite) (hs : m+2 ≤ 2*s) (ht : ∀ j, 0 ≤ t j)
    (hm : (times t).card = m) (hi : Fintype.card I ≤ m+2)
    (hL : ∀ i, L i ∈ D) (hp : Prob p) (hq : Prob q)
    (he : ∀ j, signal L p (t j) = signal L q (t j))
    (hw : ∀ T ∈ Set.Icc S H, 2*r < |signal L p T - signal L q T|) :
    ∃ A : Fin (m+2) → ℝ, (∀ i, A i ∈ D) ∧ StrictMono A ∧
      ∃ F G, Sparse s (Set.range A) F ∧ Sparse s (Set.range A) G ∧
        (∀ j, F (t j) = G (t j)) ∧ ∀ T ∈ Set.Icc S H, 2*r < |F T - G T| := by
  obtain ⟨A,hA,ha,e,hc⟩ := order_cover hD hL hi
  obtain ⟨a,ha',h₁⟩ := shift_catalogue A e hp
  obtain ⟨b,hb',h₂⟩ := shift_catalogue A e hq
  rw [hc] at h₁ h₂
  obtain ⟨u,v,_,_,hu,hv,he',_,hmax⟩ :=
    sparse_schedule_pair (D:=Set.range A) (fun i => ⟨i,rfl⟩) ha hs ht hm
  refine ⟨A,hA,ha,_,_,hu,hv,he',fun T hT => ?_⟩
  have hd := hmax (fun i => response (A i) T) a b ha' hb' (fun j => by
    change |signal A a (t j) - signal A b (t j)| ≤ 2 * 0
    rw [h₁,h₂,he,sub_self,abs_zero,mul_zero])
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at hd
  apply lt_of_lt_of_le _ hd
  change 2*r < |signal A a T - signal A b T|
  rw [h₁,h₂]
  exact hw T hT

/-- For every requested upper horizon H, one graph and one pair
work simultaneously at every point and target time in [S,H]. -/
theorem late_noisy (ht : ∀ j, 0 ≤ t j) (he : ∀ j, 0 ≤ ε j)
    (hm : (times (exactTimes t ε)).card = m) (hs : m+2 ≤ 2*s)
    (hD : Slow D) (hr : 0 ≤ r) (hr' : r < 1/2) :
    ∃ S : ℝ, 0 < S ∧ ∀ H : ℝ, S ≤ H →
      ∃ (L : Fin (m+2) → ℝ) (k : Graph (Fin (m+2))),
        (∀ i, L i ∈ D) ∧ StrictMono L ∧ Design L k ∧
        ∀ (g : Phase (Fin (m+2)) → EOS) (M : ℝ), (∀ i, (g i).cv = 1) → 0 ≤ M →
          ∃ u v, ∃ y : J → ℝ, SparseFlow s L g M k u ∧ SparseFlow s L g M k v ∧
            read g u = read g v ∧
            (∀ x j, |y j - cumulative k u x (t j)| ≤ ε j ∧
              |y j - cumulative k v x (t j)| ≤ ε j) ∧
            ∀ x, ∀ T ∈ Set.Icc S H, 2*r < |cumulative k u x T - cumulative k v x T| := by
  obtain ⟨d,hd,_,hd'⟩ := small_band t he zero_lt_one
  let U := D ∩ Set.Ioo 0 d
  have h₀ : (0:ℝ) ∈ closure U := cutoff hD hd
  have hinf : U.Infinite := by
    intro hf
    rw [hf.isClosed.closure_eq] at h₀
    exact (lt_irrefl (0:ℝ)) h₀.2.1
  have hn (j) : 0 ≤ exactTimes t ε j := by unfold exactTimes; split <;> simp [ht]
  obtain ⟨w,_,_,_,hc⟩ := positive_schedule hn hm
  let A := fun i l => response l (w i)
  have ha (i) : ContinuousAt (A i) 0 := by unfold A response; fun_prop
  obtain ⟨S,hS,h⟩ := window (fun _ hl => hl.2.1) h₀ ha hr hr'
  refine ⟨S,hS,fun H hH => ?_⟩
  obtain ⟨Z,p,q,hZ,hp,hq,hmatch,hw⟩ := h H hH
  have he' (j) : signal Z p (exactTimes t ε j) = signal Z q (exactTimes t ε j) := by
    rcases hc j with h₁ | ⟨i,h₁⟩
    · simp [h₁,signal,dot,response_zero]
    rw [←h₁]
    exact hmatch i
  obtain ⟨L,hL,hl,F,G,hF,hG,hdata,hgap⟩ :=
    sparse_window hinf hs hn hm (by simp [Budget]) hZ hp hq he' hw
  obtain ⟨k,hk⟩ := design L (fun i => (hL i).2.1)
  refine ⟨L,k,fun i => (hL i).1,hl,hk,fun g M hg hM => ?_⟩
  obtain ⟨u,v,hu,hv,hread,hval⟩ := sparse_twins hk hg hM hF hG
  let y := fun j => if ε j = 0 then F (t j) else 0
  refine ⟨u,v,y,hu,hv,hread,fun x j => ?_,fun x T hT => ?_⟩
  · rw [(hval x _ (ht j)).1,(hval x _ (ht j)).2]
    by_cases hj : ε j = 0
    · have hh : F (t j) = G (t j) := by simpa [exactTimes,hj] using hdata j
      simp [y,hj,hh]
    rw [show y j = 0 by simp [y,hj]]
    exact ⟨band_data (fun i => (hL i).2) hF hd' ht j hj,
      band_data (fun i => (hL i).2) hG hd' ht j hj⟩
  have h₁ := hval x T (hS.le.trans hT.1)
  rw [h₁.1,h₁.2]
  exact hgap T hT

/-- Below the exact sample threshold, every fixed proposed radius
smaller than one half eventually fails at every sufficiently late time. -/
theorem eventual_failure (ht : ∀ j, 0 ≤ t j) (he : ∀ j, 0 ≤ ε j)
    (hD : Slow D) (hr : 0 ≤ r) (hr' : r < 1/2)
    (hs : (times (exactTimes t ε)).card+2 ≤ 2*s) :
    ∀ᶠ T : ℝ in atTop, ¬ Forecast s D t ε T r := by
  obtain ⟨S,_,h⟩ := late_noisy ht he rfl hs hD hr hr'
  apply eventually_atTop.mpr
  refine ⟨S,fun T hT => ?_⟩
  obtain ⟨L,k,hL,_,hk,hw⟩ := h T hT
  let e : EOS := ⟨2,0,0,1,by norm_num,le_rfl,one_pos⟩
  obtain ⟨u,v,y,hu,hv,_,hy,hg⟩ := hw (fun _ => e) 0 (fun _ => rfl) le_rfl
  have hl : Set.range L ⊆ D := by rintro _ ⟨i,rfl⟩; exact hL i
  rintro ⟨R,hR⟩
  have h₁ := hR _ (widen (sparse_history hk hu 0) hl) y (fun j => (hy 0 j).1)
  have h₂ := hR _ (widen (sparse_history hk hv 0) hl) y (fun j => (hy 0 j).2)
  exact (not_le_of_gt (hg 0 T ⟨hT,le_rfl⟩)) (two_points h₁ h₂)

/-- The all-horizon minimax radius is exactly zero or exactly one half.
The prediction rule is allowed to change with the forecast time. -/
theorem dichotomy (ht : ∀ j, 0 ≤ t j) (he : ∀ j, 0 ≤ ε j)
    (hD : Slow D) (hn : ∀ l ∈ D, 0 ≤ l) (hr : 0 ≤ r) :
    (∀ T : ℝ, 0 ≤ T → Forecast s D t ε T r) ↔
      2*s ≤ (times (exactTimes t ε)).card+1 ∨ 1/2 ≤ r := by
  constructor
  · intro h
    by_contra! hw
    have hf := eventual_failure ht he hD hr hw.2 (s:=s) (by omega)
    obtain ⟨T,hT,hT'⟩ := ((eventually_ge_atTop 0).and hf).exists
    exact hT' (h T hT)
  rintro (hs|hs) T hT
  · obtain ⟨R,hR⟩ := (noisy_threshold (infinite_of_slow hD) hn ht he hT).mpr
      (Or.inr (Or.inr hs))
    exact ⟨R,fun H hH y hy => by rw [hR H hH y hy,sub_self,abs_zero]; exact hr⟩
  refine ⟨fun _ => 1/2,fun H hH y hy => ?_⟩
  obtain ⟨L,p,hL,hp,hh⟩ := hH
  have hq := subprobability (half t ε hT) (fun i => hn _ (hL i)) hp.1 hp.2.le
    (y:=y) (fun j => by rw [← hh _ (ht j)]; exact hy j)
  rw [hh T hT]
  exact le_trans (by simpa [dot] using hq) hs

omit [Fintype J] in
/-- A strictly positive floor makes a constant prediction sufficient
at all sufficiently late times, even without using a single reading. -/
theorem eventually_easy (hD : ∀ l ∈ D, 0 < l) (hn : ¬ Slow D) (hr : 0 < r) :
    ∀ᶠ T : ℝ in atTop, Forecast s D t ε T r := by
  unfold Slow at hn
  rw [Metric.mem_closure_iff] at hn
  push_neg at hn
  obtain ⟨l,hl,hfloor⟩ := hn
  have hmin (x) (hx : x ∈ D) : l ≤ x := by
    simpa [Real.dist_eq,abs_of_pos (hD x hx)] using hfloor x ⟨hx,hD x hx⟩
  have hh := late_mode hl.le
  rw [jump,if_neg hl.ne'] at hh
  filter_upwards [eventually_ge_atTop (0:ℝ),hh.eventually_const_lt
    (show 1-r < 1 by linarith)] with T hT hL
  refine ⟨fun _ => 1,fun H hH _ _ => ?_⟩
  obtain ⟨L,p,hP,hp,he⟩ := hH
  rw [he T hT,abs_sub_comm]
  refine cluster_mixture hp (fun i => ?_)
  have hle : response l T ≤ response (L i) T := by
    apply sub_le_sub_left
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonpos_left (hmin _ (hP i)) (by norm_num)) hT)
  rw [abs_of_nonneg (sub_nonneg.mpr (show response (L i) T ≤ 1 from
    sub_le_self _ (Real.exp_pos _).le))]
  exact sub_le_comm.mp (hL.le.trans hle)

/-- A complete late-time test on every set of strictly positive rates.
Below the threshold, even a very thin accumulation at zero suffices.
Zero itself, if isolated, must not be treated as a positive rate. -/
theorem criterion (hD : ∀ l ∈ D, 0 < l) (ht : ∀ j, 0 ≤ t j) (he : ∀ j, 0 ≤ ε j)
    (hr : 0 < r) (hr' : r < 1/2) :
    (∀ᶠ T in atTop, ¬ Forecast s D t ε T r) ↔
      Slow D ∧ (times (exactTimes t ε)).card + 2 ≤ 2*s := by
  constructor
  · intro h
    have hslow : Slow D := by
      by_contra hn
      obtain ⟨_,ha,hb⟩ := (h.and (eventually_easy (t:=t) (ε:=ε) (s:=s) hD hn hr)).exists
      exact ha hb
    refine ⟨hslow,?_⟩
    obtain ⟨T,hT,hf⟩ := ((eventually_ge_atTop 0).and h).exists
    by_contra! hn
    exact hf (((dichotomy (s:=s) ht he hslow (fun x hx => (hD x hx).le) hr.le).mpr
      (Or.inl (by omega))) T hT)
  rintro ⟨hs,hc⟩
  exact eventual_failure ht he hs hr.le hr' hc

theorem geometric {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    Slow (Set.range (fun n : ℕ => x^n)) := by
  apply mem_closure_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hx.le hx')
  exact Filter.Eventually.of_forall fun n => ⟨⟨n,rfl⟩,pow_pos hx n⟩

end Kasumi.Thermal.Free.Thin
end
#print axioms Kasumi.Thermal.Free.Thin.estimated
#print axioms Kasumi.Thermal.Free.Thin.anchors
#print axioms Kasumi.Thermal.Free.Thin.monotone_response
#print axioms Kasumi.Thermal.Free.Thin.expectation
#print axioms Kasumi.Thermal.Free.Thin.window
#print axioms Kasumi.Thermal.Free.Thin.infinite_of_slow
#print axioms Kasumi.Thermal.Free.Thin.cutoff
#print axioms Kasumi.Thermal.Free.Thin.order_cover
#print axioms Kasumi.Thermal.Free.Thin.sparse_window
#print axioms Kasumi.Thermal.Free.Thin.late_noisy
#print axioms Kasumi.Thermal.Free.Thin.eventual_failure
#print axioms Kasumi.Thermal.Free.Thin.dichotomy
#print axioms Kasumi.Thermal.Free.Thin.eventually_easy
#print axioms Kasumi.Thermal.Free.Thin.criterion
#print axioms Kasumi.Thermal.Free.Thin.geometric

def main : IO Unit := do
  IO.println "No interval of rates is needed. Arbitrarily slow positive rates suffice."
  IO.println "For m statistics continuous at zero, two laws with at most m+2 shared nodes suffice."
