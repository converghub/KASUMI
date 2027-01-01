import orbit_error
import enclose_force
import enclose_heat

/-! All entries in a Step are read from two successive trial records
and the grid. In particular, neither the exact starting strain nor the
true temperature is needed to evaluate the mechanical budget. -/
noncomputable section
namespace Kasumi.Reaction.Orbit
open Finset Grid

structure Record (I C : Type) where
  trial : State I C
  rounded : C → ℝ
  mid : I → ℝ
  lo : C → ℝ
  hi : C → ℝ
  error : ℝ
  position : ℝ
  speed : ℝ

variable {I R C : Type} [Fintype I] [Fintype R] [Fintype C]
  (a : Coupling I R C) {h : ℝ} {s : State I C} {b d : Record I C}

def width (b : Record I C) (j : R) :=
  (∑ i, |a.g.B j i|) * b.speed

def rowCost (h : ℝ) (b : Record I C) (j : R) :=
  let l := a.g.law j
  let y := a.g.applyB b.trial.x j
  let z := a.g.applyB b.mid j
  let δ := b.error / Real.sqrt l.k
  3*l.q*(max |y| |y+h*z|+δ)^2*δ + |z| * a.dampingRadius b.lo b.hi b.rounded j

/-- A purely quartic spring needs a different strain enclosure. -/
def Supported : Prop := ∀ j, (a.g.law j).q = 0 ∨ 0 < (a.g.law j).k

structure Bounds (b : Record I C) (s : State I C) : Prop where
  mechanical : distance a.g s b.trial ≤ b.error
  displacement : ∀ i, |s.x i - b.trial.x i| ≤ b.position
  cold : b.lo ≤ s.temp
  hot : s.temp ≤ b.hi

structure Step (h : ℝ) (b d : Record I C) : Prop where
  shift : d.trial.x = Grid.shift h b.trial.x b.mid
  reflect : d.trial.v = Grid.reflect b.trial.v b.mid
  update : b.error + defect a h b.trial b.rounded b.mid (rowCost a h b) ≤ d.error
  midpoint : (b.error + d.error) / (2 * Real.sqrt a.g.lower) ≤ b.speed
  movement : b.position + h * b.speed ≤ d.position
  cold : d.lo ≤ a.stepLower h b.lo (a.g.applyB b.mid) (width a b)
  hot : a.stepUpper h b.hi (a.g.applyB b.mid) (width a b) ≤ d.hi

theorem cost (h : ℝ) (hk : Supported a) (hb : Bounds a b s) (j : R) :
    |remainder a h s b.trial b.rounded b.mid j| ≤ rowCost a h b j := by
  apply a.force_error b.rounded hb.cold hb.hot
  rcases hk j with he|he
  · exact Or.inl he
  · exact Or.inr ((strain a.g s b.trial j he).trans
      (div_le_div_of_nonneg_right hb.mechanical (Real.sqrt_nonneg _)))

theorem displacement (hh : 0 < h) {w : I → ℝ}
    (hb : Bounds a b s) (hd : Step a h b d) (hw : ∀ i, |w i-b.mid i| ≤ b.speed)
    (i : I) :
    |shift h s.x w i - d.trial.x i| ≤ d.position := by
  rw [hd.shift]
  simp only [shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [show s.x i + h * w i - (b.trial.x i + h * b.mid i) =
    s.x i - b.trial.x i + h * (w i - b.mid i) by ring]
  refine (abs_add_le _ _).trans (le_trans (add_le_add (hb.displacement i) ?_) hd.movement)
  rw [abs_mul,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left (hw i) hh.le

theorem advance (hh : 0 < h) (hk : Supported a) (hb : Bounds a b s) (hd : Step a h b d)
    {w : I → ℝ} (hw : (a.hot s.temp).residual h s.x s.v w = 0) :
    Bounds a d (a.stepAt h s w) ∧ (∀ i, |w i-b.mid i| ≤ b.speed) := by
  have he : distance a.g (a.stepAt h s w) d.trial ≤ d.error :=
    (increment a (p := a.stepAt h s w) b.rounded hh hw rfl rfl hd.shift hd.reflect
      (cost a h hk hb)).trans ((add_le_add_right hb.mechanical _).trans hd.update)
  have hm (i : I) : |w i-b.mid i| ≤ b.speed :=
    (midpoint a.g (s := s) (p := a.stepAt h s w) (w := w) rfl hd.reflect i).trans
      ((div_le_div_of_nonneg_right (add_le_add hb.mechanical he) (by positivity)).trans hd.midpoint)
  obtain ⟨hl,hu⟩ := a.step_interval hh.le hb.cold hb.hot (a.g.row_error hm)
  exact ⟨⟨he,displacement a hh hb hd hm,hd.cold.trans hl,hu.trans hd.hot⟩,hm⟩

end Kasumi.Reaction.Orbit
end
#print axioms Kasumi.Reaction.Orbit.cost
#print axioms Kasumi.Reaction.Orbit.displacement
#print axioms Kasumi.Reaction.Orbit.advance
