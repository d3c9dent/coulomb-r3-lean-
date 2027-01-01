import CoulombR12.Insertion.Split

/-! Final simultaneous insertion for R12. Adapted from ATG CoordinatesLast. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Insertion
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Sync
open Reduction.Blocks Diagonal Orbit Coordinates Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
variable {n k i j r z : ℕ} {N X Y d₀ δ M K ε η α β σ g h b a v : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {S : Set (Sym2 (Fin n))} {t : Pins.Times n}
    {D : Path (duration P Q) (Op (State n))} {L : Layout H.verts}
    {F R : SimpleGraph H.verts} {d : H.verts → ℕ} {e : Sym2 H.verts}
    {E J Z : Finset (Sym2 H.verts)} {l : List (Replay.Move H.verts)}
    {π : Plan H.verts} {W : CoordPowers z}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels

variable (u : Inputs T w cal A Λ k r M K d₀ H S t)

variable {O U₀ S₀ : Finset (Sym2 H.verts)} {ρ : ℝ} {R' : Exterior.Rules (Fin n)}

variable (np : Nonpair T w B A r d₀ M H L t J) (fit : L.Fits (duration P Q))
include u np fit

theorem final_bill (fb : Control R' T ρ) (rh : R'.H = H)
    (l : Sparse H A.A ε α T.size T.l.one) (q : Sparse H A.A ε α T.size T.r.one)
    (dis : Disjoint S₀ J) {m : ℝ} (hN : (J.card:ℝ) ≤ m) (hr : |v| ≤ 1)
    (reg : (L.matrix T.ha (lastStage T S₀ (J ∪ holes H) v)).det ≠ 0)
    (y : L.Bound T.ha (lastStage T S₀ (J ∪ holes H) v) Y) :
    L.Cost T.ha (lastStage T S₀ (J ∪ holes H) v) (lastForce T (J ∪ holes H))
      (flat (constant cal M)) (finalFee (Scales.params w r) (constant cal M) ρ A.A ε α n m) Y := by
  have e := fb.connected rh ((external_base T S₀).stage (lastForce T (J ∪ holes H)) v) y
  have z := nonpair_bill u np fit fb.short hr dis Finset.subset_union_left
    reg y fb.nonneg e hN
  rw [lastForce,T.pile_union _ _ (holes_out np.mem)]
  simpa only [add_zero,finalFee] using (z.add (holes_bill l q y)).add e

end
end CoulombR12.Insertion
