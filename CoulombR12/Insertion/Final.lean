import CoulombR12.Insertion.Last

/-! Final simultaneous insertion for R12. Adapted from ATG CoordinatesFinal. -/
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

variable {d₁ : ℝ}
theorem install_final (fb : Control R' T (feed α σ n)) (rh : R'.H = H)
    (l : Sparse H A.A ε α T.size T.l.one) (q : Sparse H A.A ε α T.size T.r.one)
    (dis : Disjoint S₀ J) (eq : S₀ ∪ J = edges H.coe) (hN : (J.card:ℝ) ≤ d₁*Real.log n)
    (ro : Room ((n:ℝ)^((Scales.params w r).chi/1000)) ((n:ℝ)^((Scales.params w r).chi/500)) (flat (constant cal M))
      (lateFee (Scales.params w r) (constant cal M) α σ A.A ε d₁ n) δ)
    (old : L.Bound T.ha (T.base S₀) ((n:ℝ)^((Scales.params w r).chi/1000)))
    (reg : (L.matrix T.ha (T.base S₀)).det ≠ 0) :
    (L.matrix T.ha T.whole).det ≠ 0 ∧ L.Bound T.ha T.whole ((n:ℝ)^((Scales.params w r).chi/500)) ∧
    Real.exp (-δ)*|(L.matrix T.ha (T.base S₀)).det| ≤ |(L.matrix T.ha T.whole).det| := by
  have e := last_eq T dis eq
  rw [lastStage,stage,one_smul] at e
  rw [← e]
  exact ro.use fit old reg (last_acc T (J ∪ holes H)) (fun v hr ok Y y =>
    final_bill u np fit fb rh l q dis hN (by rw [abs_of_nonneg hr.1]; exact hr.2) ok y)

end
end CoulombR12.Insertion
