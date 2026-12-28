import DeepFloorPremium
import DeepFloorReservoir
import DeepFloorReject

noncomputable section
namespace Kasumi.Grid.Deep.Tide
open Finset Real Large Extra
variable {h w : ℕ} [NeZero h] [NeZero w]
open Large.Window Band
variable {D : Plan} {Q : Bool → ℝ} {d e : ℝ}

variable {m q k n j l a₀ a₁ a₂ a₃ : ℕ} {t : ℕ → ℕ} {s : Multi.Book}
  {u v δ a c J L scale ε : ℝ}
open Extra.Multi

theorem advantage (hr : Supply D δ)
    (hx : intercept D = a) (hy : rise D = c) (hc : 0 ≤ c)
    (hm : q+m = 5120) (hz : ∀ x ≤ 2*m, |drift 128 80 (q+x)| ≤ D.z)
    (hv : averageWeight a c = v) (hv' : 0 ≤ v)
    (hn : n ≤ 80) (hu : 0 ≤ u)
    (ht : 64*c*n*(n+1:ℝ) ≤ (a+c*(n+1:ℝ)-u)*(10240-k:ℕ))
    (hJ : J = 3360*c) (hL : L = (91/15)*c)
    (he : ε ≤ v*m+J) (hkn : k ≤ 3740) (hq : k ≤ q)
    (hs : ∀ i ∈ s, i.x ≤ 2*m ∧ q+i.x+k ≤ 10240) (hs' : 0 < scale)
    (h0 : scale*(ε+(v*m+2*J-ε)*δ+L) = a₀) (h1 : scale*(v*δ) = a₁)
    (h2 : scale*u = a₂) (h3 : scale*(269*c) = a₃) (hj : j+l ≤ k)
    (hw : Spread.verify 10240 q k j l m a₀ a₁ a₂ a₃ s t = true) :
    ¬ RandomCan (unitGrid (2*512) (2*512)) (slab (2*512) (2*512) 512) k ε := by
  have hN : Fintype.card Place = 10240 := by norm_num [Place,Label,Cell]
  have htt : Remains univ (weights a c) k u := by
    apply trimmed u (a+c*(n+1:ℝ))
    rwa [weights_cut _ _ hc _ hn,hN]
  refine Spread.barrier (b:=offset a c) hu hv' (by rw [hJ]; positivity) he (D.local_read)
    hN (by omega) hq hs ?_ htt (Spread.coefficients _ _ hc hkn) hs' h0 h1 h2 h3 hj hw
  intro x h
  have hp := supply_slab hr (hz x h)
  rw [hx,hy] at hp
  refine ⟨h,hp,?_⟩
  rw [← hv,hJ,hL]
  exact chop hm a c hc x



end Kasumi.Grid.Deep.Tide
#print axioms Kasumi.Grid.Deep.Tide.advantage
