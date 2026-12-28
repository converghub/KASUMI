import DeepFloorGoal
import DeepFloorWaves
import DeepFloorBarrier

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band
variable {D : Plan} {Q : Bool → ℝ} {d e : ℝ}

/-- Routing expenses must be paid separately on each population. -/
def Supply (D : Plan) (δ : ℝ) :=
  ∀ p : ℕ, |drift 128 80 p| ≤ D.z →
    ∃ bill : Finset Place → ℝ, mass univ p bill ≤ (Fintype.card Place).choose p * δ ∧
      ∀ A : Finset Place, A.card = p → 0 ≤ bill A ∧
        (bill A < 1 → Input (unitGrid (2*512) (2*512)) (D.reports A))

theorem supply_slab {δ : ℝ} (r : Supply D δ)
    {p : ℕ} (hp : |drift 128 80 p| ≤ D.z) :
    Slab (unitGrid (2*512) (2*512)) (slab (2*512) (2*512) 512) D.reports p
      (weights (intercept D) (rise D)) (offset (intercept D) (rise D)) δ := by
  obtain ⟨bill,ht,hh⟩ := r p hp
  exact ⟨bill,ht,fun A ha => ⟨(hh A ha).1,fun hu =>
    ⟨target_sum D A,(hh A ha).2 hu⟩⟩⟩

variable {m q k n j l a₀ a₁ a₂ : ℕ} {t : ℕ → ℕ} {s : Multi.Book}
  {u v δ a c J L scale ε : ℝ}
open Extra.Multi

theorem reject (hr : Supply D δ)
    (hx : intercept D = a) (hy : rise D = c) (hc : 0 ≤ c)
    (hm : q+m = 5120) (hz : ∀ x ≤ 2*m, |drift 128 80 (q+x)| ≤ D.z)
    (hv : averageWeight a c = v) (hv' : 0 ≤ v)
    (hn : n ≤ 80) (hu : 0 ≤ u)
    (ht : 64*c*n*(n+1:ℝ) ≤ (a+c*(n+1:ℝ)-u)*(10240-k:ℕ))
    (hJ : J = 3360*c) (hL : L = (91/15)*c)
    (he : ε ≤ v*m+J) (hkn : k < 10240) (hq : k ≤ q)
    (hs : ∀ i ∈ s, i.x ≤ 2*m ∧ q+i.x+k ≤ 10240) (hs' : 0 < scale)
    (h0 : scale*(ε+(v*m+2*J-ε)*δ+L) = a₀) (h1 : scale*(v*δ) = a₁)
    (h2 : scale*u = a₂) (hj : j+l ≤ k)
    (hw : verify 10240 q k j l m a₀ a₁ a₂ s t = true) :
    ¬ RandomCan (unitGrid (2*512) (2*512)) (slab (2*512) (2*512) 512) k ε := by
  have hN : Fintype.card Place = 10240 := by norm_num [Place,Label,Cell]
  have htt : Remains univ (weights a c) k u := by
    apply trimmed u (a+c*(n+1:ℝ))
    rwa [weights_cut _ _ hc _ hn,hN]
  refine barrier (b:=offset a c) hu hv' (by rw [hJ]; positivity) he (D.local_read)
    hN hkn hq hs ?_ htt hs' h0 h1 h2 hj hw
  intro x h
  have hp := supply_slab hr (hz x h)
  rw [hx,hy] at hp
  refine ⟨h,hp,?_⟩
  rw [← hv,hJ,hL]
  exact chop hm a c hc x


end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.reject
