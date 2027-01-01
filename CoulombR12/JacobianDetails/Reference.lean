import CoulombR12.Response.Power

/-! The product of singleton runs and pair transfers before the coarse bound of eq:Gzero. The prefactor here is one. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.JacobianDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
variable {n : ℕ} {a : ℝ} {V : Set (Fin n)} {L : Layout V}
    {ha : 0 ≤ a} {A : Path a (Op (State n))} {g : Force a V} {P η X Y r : ℝ}

open Response
open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Exterior Reduction.Blocks PinMoment Layout
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {τ : Pins.Times n}
    {M : SimpleGraph H.verts} {L : Layout H.verts} {d : H.verts → ℕ}
    {C B ε ν : ℝ} {i j l p : H.verts} {t u : ℝ} {x : R3} {χ : Sym2 (Fin n) → Prop}
open Coordinates.Tree Passages
variable {w : Coordinates.Range} {A : Graph.Settings} {r : ℕ}
    {V : VlasovBackground} {F : SimpleGraph H.verts} {ρ : H.verts → ℝ}
    {root : H.verts → H.verts} {k : ℕ} {h Z D : ℝ}
attribute [local irreducible] Coordinates.Range.g Scales.levels Sync.size

theorem runs (g : Scheme T H L M d τ C B ε (Response.exponent V w r) χ)
    (h : (edges M).card ≤ w.g) (he : 0 ≤ ε) :
    L.Bound T.ha (T.ref M)
      ((n:ℝ)^(6*ε*(2*(w.g:ℝ)+1)+8*w.g*((Pruning.cells V:ℝ)+1)*Scales.levels w (r+1))) := by
  have y := g.Gzero h he (Response.exponent_pos ..).le
  rw [Response.exponent, show 3 * (8 * ((Pruning.cells V:ℝ)+1)*Scales.levels w (r+1)/3)*w.g =
    8*w.g*((Pruning.cells V:ℝ)+1)*Scales.levels w (r+1) by ring] at y
  exact y

end
end CoulombR12.JacobianDetails
