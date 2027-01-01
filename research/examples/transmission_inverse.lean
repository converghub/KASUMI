import transmission_join

/-! Recover the wave curves from the two jump equations. The competitors
specify pressure, contact velocity and two positive propagation speeds.
They need not be produced by the pressure solver. -/
noncomputable section
namespace Kasumi.Transmission

structure Fan where
  q : ℝ
  v : ℝ
  left : ℝ
  right : ℝ

structure Compression (a : Medium) (p q u s : ℝ) : Prop where
  faster : p < q
  direction : 0 < s
  kin : s * (J a p - J a q) = u
  force : s * (a.rho * u) = q-p

def Outgoing (a b : Medium) (p : ℝ) (f : Fan) :=
  Compression a p f.q (jump a 1 p - f.v) f.left ∧
  Compression b 1 f.q f.v f.right

variable {a b : Medium} {p q u s : ℝ}

theorem resolve (hp : 1 ≤ p) (h : Compression a p q u s) :
    u = jump a p q ∧ s = speed a p q := by
  have hj := sub_pos.mpr (J_falls a hp (hp.trans h.faster.le) h.faster)
  have hu : 0 < u := h.kin ▸ mul_pos h.direction hj
  have he : a.rho*u^2 = a.rho*(jump a p q)^2 := by
    rw [jump_sq a hp h.faster.le,← h.force]
    linear_combination -a.rho*u*h.kin
  have hu' := (sq_eq_sq₀ hu.le (jump_pos a hp h.faster).le).mp
    (mul_left_cancel₀ a.density.ne' he)
  exact ⟨hu',(eq_div_iff hj.ne').mpr (h.kin.trans hu')⟩

theorem two_shocks (h : Harder a b) (hp : 1 < p) : ∃! f, Outgoing a b p f := by
  obtain ⟨q,hq,hu⟩ := match_unique h hp
  obtain ⟨hs,hx,hv⟩ := rankine_hugoniot a hp.le hq.1
  obtain ⟨ht,hy,hw⟩ := rankine_hugoniot b le_rfl (hp.trans hq.1)
  have he := hq.2
  unfold sumJump at he
  refine ⟨⟨q,jump b 1 q,speed a p q,speed b 1 q⟩,⟨?_,hp.trans hq.1,ht,hy,hw⟩,?_⟩
  · change Compression a p q (jump a 1 p - jump b 1 q) (speed a p q)
    rw [show jump a 1 p - jump b 1 q = jump a p q by linarith]
    exact ⟨hq.1,hs,hx,hv⟩
  · rintro ⟨y,v,l,r⟩ ⟨hl,hr⟩
    obtain ⟨hv',hr'⟩ := resolve le_rfl hr
    obtain ⟨hk,hl'⟩ := resolve hp.le hl
    have hm : Matched a b p y :=
      ⟨hl.faster,by change jump a p y + jump b 1 y = _
                    change jump a 1 p - v = jump a p y at hk
                    change v = jump b 1 y at hv'
                    linarith only [hk,hv']⟩
    obtain rfl := hu y hm
    simp only [Fan.mk.injEq]
    exact ⟨trivial,hv',hl',hr'⟩

theorem pressure_bracket {l r : ℝ} (hp : 1 < p) (hq : Matched a b p q)
    (hl : p ≤ l) (hr : p ≤ r) (hlo : sumJump a b p l ≤ jump a 1 p)
    (hhi : jump a 1 p ≤ sumJump a b p r) : l ≤ q ∧ q ≤ r := by
  constructor
  · by_contra! h
    linarith only [hlo,hq.2,sum_rises a b hp hq.1.le hl h]
  · by_contra! h
    linarith only [hhi,hq.2,sum_rises a b hp hr hq.1.le h]

end Kasumi.Transmission
end
#print axioms Kasumi.Transmission.resolve
#print axioms Kasumi.Transmission.two_shocks
#print axioms Kasumi.Transmission.pressure_bracket
