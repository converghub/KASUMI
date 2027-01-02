import medium_ann_load

/-! Mechanical energy and three dissipative powers per unit azimuth
and unit axial length. The inner radius is √q and q' = 2h. -/

noncomputable section
namespace Kasumi.FreeBoundary.Medium.Annulus

structure ShellPositive (d : LoadModel) : Prop where
  hL : 0 < d.L
  hA : 0 < d.A
  hl : 0 < d.ρl
  hs : 0 < d.ρs
  hG : 0 < d.G
  hα : 0 ≤ d.α
  hμ : 0 ≤ d.μ
  hη : 0 ≤ d.η

def shellStore (d : LoadModel) (q h : ℝ) :=
  loadMass d q*h^2/2 + d.G/4*(q-d.b^2)*
    ((Real.log (d.b^2+2*(d.L+d.A))-Real.log (d.b^2+2*d.L)) -
      (Real.log (q+2*(d.L+d.A))-Real.log (q+2*d.L)))

def shellDrag (d : LoadModel) (q h : ℝ) :=
  d.α*h^2/2*(Real.log (q+2*d.L)-Real.log q)

def shellLiquid (d : LoadModel) (q h : ℝ) :=
  2*d.μ*h^2*(1/q-1/(q+2*d.L))

def shellSolid (d : LoadModel) (q h : ℝ) :=
  2*d.η*h^2*(1/(q+2*d.L)-1/(q+2*(d.L+d.A)))

namespace ShellPositive

theorem mass {d : LoadModel} {q : ℝ} (hd : ShellPositive d) (hq : 0 < q) :
    0 < loadMass d q :=
  load_mass_pos hd.hL hd.hA hd.hl hd.hs hq

end ShellPositive

end Kasumi.FreeBoundary.Medium.Annulus

#print axioms Kasumi.FreeBoundary.Medium.Annulus.ShellPositive.mass
