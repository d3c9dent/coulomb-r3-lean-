import CoulombR12.InterpolationDetails.Tail

/-! The effective retained kernel is paid in every stamp bin at once, with zero preceding weight at the first bin. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.InterpolationDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 CoulombR3.Section3 Repeat Sync
open Passages Angles Graph CycleMix
variable {N W H Q X M ζ ξ a u v : ℝ}

open Passages.Individual
variable {n : ℕ} {B : VlasovBackground} {D : Calibration B} {P P' : GroupSystem n}
    {w : Coordinates.Range} {b₀ : Settings} {p : LocalEdge P} {q : LocalEdge P'}
    {Λ : Finset ℝ} {d : ℝ} {I : Set ℝ}
attribute [local irreducible] Coordinates.Range.R Coordinates.Range.g

open Coordinates
open Centres (l rgt Model)
open WordBounds ExteriorBounds
variable {T : Twin P P'} {C ε : ℝ} {U L : Full n}

theorem bins (z : Comparison T D w b₀ U Λ d M ε C)
    (ext : ∀ e ∈ L.edgeSet, outer U e) :
    let f := stamps B b₀ T.size (l T) P.t₁
    let g := stamps B b₀ T.size (rgt T) P'.t₁
    ∃ a : Sym2 (Fin n) → Model (Pruning.cells B), ∀ e ∈ L.edgeSet,
      Pair.Paid T D w b₀ C e (a e) ∧
      ∀ j, (a e).keep (T.kE e) (Centres.portion T B j) ≤
        ENNReal.ofReal (C*b₀.A*Real.log n*Real.sqrt
          ((prevWeight f e j+f e j)*(prevWeight g e j+g e j))) := by
  intro f g
  obtain ⟨a,paid⟩ := z.choose ext
  refine ⟨a,fun e he => ⟨paid e he,fun j => ?_⟩⟩
  rw [add_comm (prevWeight f e j),add_comm (prevWeight g e j)]
  exact (paid e he).bins j

end
end CoulombR12.InterpolationDetails
