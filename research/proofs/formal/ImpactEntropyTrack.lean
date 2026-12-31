import ImpactEntropyBalance

/-! Forward and reflected packets. Across a forward shock the signed
relative mass flux is negative. Across a reflected shock it is positive.
The same entropy jump law therefore yields positive production in both
directions. -/
noncomputable section
namespace Kasumi.Impact.Incident
open Coupled Wedge Entropy

variable (i : Incident) (b : Load) (f g : ℝ → ℝ) (x t : ℝ)
variable (l r : Line) (H : ℝ → ℝ) {a e : ℝ} {φ : Scalar}

def forwardPair : Row :=
  (Row.cell l (path 0 0 i.s) (i.before f x t)).join
    (.cell (path 0 0 i.s) r (i.incoming g 0 0)) (i.a.work i.d) (i.a.heat i.d)

def forwardCut (φ : Scalar) (y : ℝ) :=
  cut φ l (path 0 0 i.s) (i.before f x t) (H i.post.entropy) y +
  cut φ (path 0 0 i.s) r (i.incoming g 0 0) (H i.a.entropy) y

theorem forward_balance (hv : (i.forwardPair f g x t l r).valid a e)
    (ha : a < e) (hp : ContDiff ℝ 1 φ) (hw : Vanishes φ) :
    Balance a e l r (sample φ (fluid i.a.g H) (i.forwardPair f g x t l r))
      (i.forwardCut f g x t l r H φ a) (i.forwardCut f g x t l r H φ e)
      (edge a e φ l (i.before f x t) (H i.post.entropy))
      (edge a e φ r (i.incoming g 0 0) (H i.a.entropy))
      (span a e (path 0 0 i.s) φ * i.incidentRate H) := by
  simp only [forwardPair,Row.valid,Row.east,Row.west,Row.first,Row.last] at hv
  obtain ⟨p,q,_,h⟩ := hv
  have u := Balance.panel p ha hp hw (fluid i.a.g H) (H i.post.entropy)
    (fun z _ _ => congrArg H (i.entropy_before f x t z))
  have v := Balance.panel q ha hp hw (fluid i.a.g H) (H i.a.entropy)
    (fun z _ _ => congrArg H (i.a.entropy_branch _ _ z))
  have hs (z : X) : through (mass (i.incoming g 0 0)) (path 0 0 i.s).s z = -i.Z := by
    rw [mass_flux]
    change i.a.ρ * (0-i.a.s i.d) = -i.a.Z i.d
    rw [zero_sub,mul_neg,i.a.rho_s]
  have hj : edge a e φ (path 0 0 i.s) (i.incoming g 0 0) (H i.a.entropy) -
      edge a e φ (path 0 0 i.s) (i.before f x t) (H i.post.entropy) =
      span a e (path 0 0 i.s) φ * i.incidentRate H := by
    rw [←sub_eq_zero.mp (Entropy.continuity p q h hp (H i.post.entropy)),
      moving hs,moving hs,incidentRate]
    ring
  simpa only [forwardPair,sample_join,Row.east,forwardCut,zero_add] using u.join v hj

def trackCut (φ : Scalar) (y : ℝ) :=
  if i.delta b = 0 then cut φ l r (i.before f x t) (H i.post.entropy) y
  else
    cut φ l (path x t (i.rear b)) (i.before f x t) (H i.post.entropy) y +
    cut φ (path x t (i.rear b)) (path x t (i.tip b)) (i.middle b f x t)
      (H i.post.entropy) y +
    cut φ (path x t (i.tip b)) r (i.after b f x t) (H (i.out b).entropy) y

theorem trackCut_start (φ : Scalar) (hr : Wedge.pos r t = x) :
    i.trackCut b f x t l r H φ t =
      H i.post.entropy * slice t (Wedge.pos l t) x (test φ (mass (i.before f x t))) := by
  simp only [trackCut,cut,hr,path_start,slice_zero,mul_zero,add_zero,ite_self]

theorem trackCut_zero {y : ℝ} (h : ∀ z : X, z 0 = y → φ z = 0) :
    i.trackCut b f x t l r H φ y = 0 := by
  simp only [trackCut,cut_zero h,add_zero,ite_self]

theorem tip_source (ha : t ≤ a) (hp : ContDiff ℝ 1 φ)
    (p : Panel a e (path x t (i.rear b)) (path x t (i.tip b)) (i.middle b f x t))
    (q : Panel a e (path x t (i.tip b)) r (i.after b f x t)) :
    edge a e φ (path x t (i.tip b)) (i.after b f x t) (H (i.out b).entropy) -
      edge a e φ (path x t (i.tip b)) (i.middle b f x t) (H i.post.entropy) =
      span a e (path x t (i.tip b)) φ * i.reflectedRate b H := by
  have hc := Entropy.continuity p q (i.packet_tail b f x t ha) hp (H (i.out b).entropy)
  rcases le_or_gt (i.delta b) 0 with h|h
  · rw [i.reflectedRate_zero b H h,mul_zero,(i.entropy_release b h).1] at *
    exact hc
  have hs (z : X) : through (mass (i.middle b f x t)) (path x t (i.tip b)).s z =
      i.post.Z (i.rise b) := by
    rw [middle,if_neg (not_lt.mpr h.le),tip,if_neg (not_lt.mpr h.le),mass_flux]
    change i.post.ρ * (i.v - (i.v - i.post.s (i.rise b))) = _
    rw [sub_sub_cancel,i.post.rho_s]
  rw [sub_eq_zero.mp hc,moving hs,moving hs,reflectedRate]
  ring

theorem track_balance (hv : (i.track b f x t l r).valid a e)
    (ha : t ≤ a) (he : a < e) (hp : ContDiff ℝ 1 φ) (hw : Vanishes φ) :
    Balance a e l r (sample φ (fluid i.a.g H) (i.track b f x t l r))
      (i.trackCut b f x t l r H φ a) (i.trackCut b f x t l r H φ e)
      (edge a e φ l (i.before f x t) (H i.post.entropy))
      (edge a e φ r (i.after b f x t) (H (i.out b).entropy))
      (span a e (path x t (i.tip b)) φ * i.reflectedRate b H) := by
  by_cases h : i.delta b = 0
  · rw [track,if_pos h,Row.valid] at hv
    simp only [track,if_pos h,trackCut,i.reflectedRate_zero b H h.le,mul_zero,
      (i.entropy_release b h.le).1,i.after_match b f x t h]
    exact Balance.panel hv he hp hw (fluid i.a.g H) (H i.post.entropy)
      (fun z _ _ => congrArg H (i.entropy_before f x t z))
  simp only [track,if_neg h,packet,Row.valid,Row.east,Row.west,Row.first,Row.last] at hv
  obtain ⟨⟨p,q,_,c⟩,k,_,_⟩ := hv
  have u := Balance.panel p he hp hw (fluid i.a.g H) (H i.post.entropy)
    (fun z _ _ => congrArg H (i.entropy_before f x t z))
  have v := Balance.panel q he hp hw (fluid i.a.g H) (H i.post.entropy)
    (fun z hz ht => congrArg H (i.entropy_middle b f x t (ha.trans_lt ht) hz.2.1.2))
  have w := Balance.panel k he hp hw (fluid i.a.g H) (H (i.out b).entropy)
    (fun z _ _ => congrArg H (i.entropy_after b f x t z))
  have j := u.join v (Entropy.continuity p q c hp (H i.post.entropy))
  simpa only [track,if_neg h,packet,sample_join,Row.east,trackCut,zero_add] using
    j.join w (i.tip_source b f x t r H ha hp q k)

end Kasumi.Impact.Incident
#print axioms Kasumi.Impact.Incident.forward_balance
#print axioms Kasumi.Impact.Incident.trackCut_start
#print axioms Kasumi.Impact.Incident.trackCut_zero
#print axioms Kasumi.Impact.Incident.tip_source
#print axioms Kasumi.Impact.Incident.track_balance
