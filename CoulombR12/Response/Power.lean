import CoulombR12.Response.Zero
import CoulombR12.Insertion.Reference

/-! An explicit factor of 8 per cell for a pair gives the stated bound in eq:Gzero. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Response
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Exterior Reduction.Blocks PinMoment Layout
variable {n : ℕ} {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {τ : Pins.Times n}
    {M : SimpleGraph H.verts} {L : Layout H.verts} {d : H.verts → ℕ}
    {C B ε ν : ℝ} {i j l p : H.verts} {t u : ℝ} {x : R3} {χ : Sym2 (Fin n) → Prop}
open Coordinates.Tree Passages
variable {w : Coordinates.Range} {A : Graph.Settings} {r : ℕ}
    {V : VlasovBackground} {F : SimpleGraph H.verts} {ρ : H.verts → ℝ}
    {root : H.verts → H.verts} {k : ℕ} {h Z D : ℝ}
attribute [local irreducible] Coordinates.Range.g Scales.levels Sync.size

def exponent (V : VlasovBackground) (w : Coordinates.Range) (r : ℕ) :=
  8*((Pruning.cells V:ℝ)+1)*Scales.levels w (r+1)/3

theorem exponent_pos (V : VlasovBackground) (w : Coordinates.Range) (r : ℕ) :
    0 < exponent V w r := by
  unfold exponent
  have := Scales.pos w (r+1)
  positivity

theorem charge (he : 0 ≤ ε) (V : VlasovBackground) (w : Coordinates.Range) (r : ℕ) :
    6*ε*(2*(w.g:ℝ)+1)+3*exponent V w r*w.g ≤ Insertion.initialPower V w ε r := by
  have hp := (Scales.pos w (r+1)).le
  unfold Insertion.initialPower exponent
  let j := (Pruning.cells V:ℝ)
  let g := (w.g:ℝ)
  have hg : 0 ≤ g := by positivity
  have hj : 0 ≤ j := by positivity
  linarith only [he,hp,mul_nonneg hj he,mul_nonneg hg he,mul_nonneg hj hp,mul_nonneg hg hp,
    mul_nonneg (mul_nonneg hj hg) he,mul_nonneg (mul_nonneg hj hg) hp]

theorem ref_bound (g : Scheme T H L M d τ C B ε (exponent V w r) χ)
    (h : (edges M).card ≤ w.g) (he : 0 ≤ ε) :
    L.Bound T.ha (T.ref M) ((n:ℝ)^(Insertion.initialPower V w ε r)) := by
  have n3 := T.size
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have u := g.Gzero h he (exponent_pos ..).le
  have a := Real.rpow_le_rpow_of_exponent_le nn (charge he V w r)
  exact ⟨u.1.trans a,fun p f i x m t ht j => (u.2 p f i x m t ht j).trans a⟩

theorem reference (g : Scheme T H L M d τ C B ε (exponent V w r) χ)
    (h : (edges M).card ≤ w.g) (p : Scales.Tiny w ε) (he : 0 ≤ ε) (idx : r ≤ w.g)
    (scale : ((Pruning.cells V:ℝ)+1)*w.p.nu ≤ 1) (j : ℕ) :
    L.Bound T.ha (T.ref M) (cap (Insertion.powers p idx scale) j n) := by
  have n3 := T.size
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have u := ref_bound g h he
  have a := Insertion.reference p idx scale nn j
  exact ⟨u.1.trans a,fun p f i x m t ht j => (u.2 p f i x m t ht j).trans a⟩

end
end CoulombR12.Response
