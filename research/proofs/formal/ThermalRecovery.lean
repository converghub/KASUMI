import ThermalTwins
import ThermalRisk

/-! Optimal recovery on an actual PDE class. A sensor can use a finite
affine filter of cumulative heat readings. Noise is charged at the output
of each filter. A predictor also sees the entire side record. -/
noncomputable section
namespace Kasumi.Thermal
open Finset PhaseAffine
open Continuum (X)
open StiffPhase (EOS)

abbrev History := X → ℝ → ℝ
abbrev Instrument := History → ℝ
abbrev Rule (I J : Type*) := Readout I → (J → ℝ) → ℝ

variable {I J K : Type*} [Fintype I]
  {L p q f : I → ℝ} {g : Phase I → EOS} {k : Graph I} {M r : ℝ}
  {A : J → I → ℝ} {ε : J → ℝ} {F : J → Instrument} {G : Instrument}

def history (k : Graph I) (u : Fluid (Phase I)) : History :=
  fun x t => cumulative k u x (max t 0)
def chart (L p : I → ℝ) : History := fun _ t => signal L p (max t 0)
def Reads (L : I → ℝ) (G : Instrument) (f : I → ℝ) :=
  ∀ p, Prob p → G (chart L p) = dot p f
def sample (t : ℝ) : Instrument := fun h => h 0 t
def filter [Fintype K] (t : K → ℝ) (a : ℝ) (b : K → ℝ) : Instrument :=
  fun h => a + dot b (fun j => sample (t j) h)

theorem sample_reads (L : I → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Reads L (sample t) (fun i => response (L i) t) := by
  intro p _
  simp [sample,chart,max_eq_left ht,signal]

theorem filter_reads [Fintype K] {t : K → ℝ} (ht : ∀ j, 0 ≤ t j)
    {a : ℝ} {b : K → ℝ} (he : ∀ i, f i = a + dot b (fun j => response (L i) (t j))) :
    Reads L (filter t a b) f := by
  intro p hp
  have hs (j : K) := sample_reads L (ht j) p hp
  simp only [filter,hs,dot,he,mul_add,mul_sum,sum_add_distrib,←sum_mul,hp.2,one_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

def Record (F : J → Instrument) (ε y : J → ℝ) (h : History) :=
  ∀ j, |y j - F j h| ≤ ε j

def Valid (g : Phase I → EOS) (M : ℝ) (k : Graph I) (F : J → Instrument)
    (ε : J → ℝ) (G : Instrument) (r : ℝ) (R : Rule I J) :=
  ∀ u, Trial g M k u → ∀ y, Record F ε y (history k u) →
    |G (history k u) - R (read g u) y| ≤ r

theorem full_pair (hk : Design L k) (hc : ∀ i, (g i).cv = 1) (hM : 0 ≤ M)
    (hp : Prob p) (hq : Prob q) :
    ∃ u v, Realized g M k u ∧ Realized g M k v ∧ read g u = read g v ∧
      history k u = chart L p ∧ history k v = chart L q := by
  obtain ⟨u,v,hu,hv,hr,hs,ht⟩ := twins hk hc hM hp hq
  exact ⟨u,v,hu,hv,hr,funext fun x => funext fun _ => hs x _ (le_max_right _ _),
    funext fun x => funext fun _ => ht x _ (le_max_right _ _)⟩

theorem necessary (hk : Design L k) (hc : ∀ i, (g i).cv = 1) (hM : 0 ≤ M)
    (hF : ∀ j, Reads L (F j) (A j)) (hG : Reads L G f)
    {R : Rule I J} (h : Valid g M k F ε G r R) : PairBound A ε f r := by
  intro p q hp hq hm
  obtain ⟨u,v,hu,hv,hr,hs,ht⟩ := full_pair hk hc hM hp hq
  obtain ⟨ha,hb⟩ := overlap hp hq hm
  let y := middle (see A p) (see A q)
  have h1 := h u hu.1 y (fun j => by rw [hs,hF j p hp]; exact ha.2 j)
  have h2 := h v hv.1 y (fun j => by rw [ht,hF j q hq]; exact hb.2 j)
  rw [hs,hG p hp,hr] at h1
  rw [ht,hG q hq] at h2
  exact two_points h1 h2

variable [Fintype J]

theorem sufficient (hk : Design L k) (hF : ∀ j, Reads L (F j) (A j)) (hG : Reads L G f)
    (g : Phase I → EOS) (M : ℝ) (h : Dual A ε f r) :
    ∃ a b, Valid g M k F ε G r (fun _ y => a + dot b y) := by
  obtain ⟨a,b,hab⟩ := h
  refine ⟨a,b,?_⟩
  intro u hu y hy
  obtain ⟨p,hp,hh⟩ := representation hk hu
  have he : history k u = chart L p :=
    funext fun x => funext fun _ => hh x _ (le_max_right _ _)
  rw [he,hG p hp]
  apply from_affine hab
  refine ⟨hp,fun j => ?_⟩
  simpa only [he,hF j p hp,see] using hy j

theorem exact_risk [Nonempty I] (hk : Design L k) (hc : ∀ i, (g i).cv = 1) (hM : 0 ≤ M)
    (hF : ∀ j, Reads L (F j) (A j)) (hG : Reads L G f)
    (he : ∀ j, 0 ≤ ε j) (hr : 0 ≤ r) :
    (∃ R, Valid g M k F ε G r R) ↔ Dual A ε f r := by
  constructor
  · rintro ⟨R,h⟩
    exact (duality A ε f r he hr).mp (necessary hk hc hM hF hG h)
  · intro h
    obtain ⟨a,b,hb⟩ := sufficient hk hF hG g M h
    exact ⟨_,hb⟩

theorem saddle [Nonempty I] (hk : Design L k) (hc : ∀ i, (g i).cv = 1) (hM : 0 ≤ M)
    (hF : ∀ j, Reads L (F j) (A j)) (hG : Reads L G f) (he : ∀ j, 0 ≤ ε j) :
    ∃ r a b u v y, 0 ≤ r ∧ Dual A ε f r ∧
      Valid g M k F ε G r (fun _ y => a + dot b y) ∧
      Realized g M k u ∧ Realized g M k v ∧ read g u = read g v ∧
      Record F ε y (history k u) ∧ Record F ε y (history k v) ∧
      |G (history k u) - G (history k v)| = 2*r ∧
      ∀ s R, Valid g M k F ε G s R → r ≤ s := by
  obtain ⟨p,q,hp,hq,hm,hr⟩ := attained A ε f he
  have hd := (duality A ε f _ he (div_nonneg (abs_nonneg _) zero_le_two)).mp hr
  obtain ⟨a,b,hb⟩ := sufficient hk hF hG g M hd
  obtain ⟨u,v,hu,hv,hr',hs,ht⟩ := full_pair hk hc hM hp hq
  obtain ⟨ha,hb'⟩ := overlap hp hq hm
  refine ⟨_,a,b,u,v,middle (see A p) (see A q),div_nonneg (abs_nonneg _) zero_le_two,
    hd,hb,hu,hv,hr',?_,?_,?_,?_⟩
  · intro j
    rw [hs,hF j p hp]
    exact ha.2 j
  · intro j
    rw [ht,hF j q hq]
    exact hb'.2 j
  · rw [hs,ht,hG p hp,hG q hq,mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  · intro s R h
    linarith only [necessary hk hc hM hF hG h p q hp hq hm]

end Kasumi.Thermal
#print axioms Kasumi.Thermal.sample_reads
#print axioms Kasumi.Thermal.filter_reads
#print axioms Kasumi.Thermal.full_pair
#print axioms Kasumi.Thermal.necessary
#print axioms Kasumi.Thermal.sufficient
#print axioms Kasumi.Thermal.exact_risk
#print axioms Kasumi.Thermal.saddle
