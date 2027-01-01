import CoulombR12.StageDetails.Envelope
import CoulombR12.OrdinaryDetails.Applied
import CoulombR12.WordDetails.Minimum
import CoulombR12.Insertion.Charges

/-! The scalar Jacobian estimate on the actual ordinary two-history edge, using a centre attaining the infimum and the exact N^(-σ) moment. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.StageDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Coordinates Passages
open PinMoment (log_budget)
variable {n i j r : ℕ} {w : Coordinates.Range} {B : VlasovBackground}
    {N A a b α σ δ ε η K C g X P E M : ℝ} {p : LocalTestParams}

open Insertion
open CoulombR3.Section3 CoulombR3.Section2.Particles Sync
open Reduction.Blocks Diagonal Orbit Coordinates Coordinates.Replay
open CoulombR3.Section3.PinMoment (edge regularAt)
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

include u

theorem actual (mem : embedEdge H e ∈ H.edgeSet)
    (x : Ordering.cost B A H T.size T.l.one e ≤ P.N^(Scales.hi w r i))
    (x' : Ordering.cost B A H T.size T.r.one e ≤ Q.N^(Scales.hi w r i))
    (quiet : Twin.Calm L T.ha D e) (dyn : Dynamic D)
    (fit : L.Fits (duration P Q)) (reg : (L.matrix T.ha D).det ≠ 0)
    (old : JacobianDetails.peak L T.ha D ≤ (n:ℝ)^(Scales.lo w r i/100))
    (pay : Paid n A.A (Scales.lo w r i) (Scales.hi w r i) w.σ δ) :
    ∀ s ∈ Icc (0:ℝ) 1,
      let C := Coordinates.stage D (boost (T.term e)) s
      (L.matrix T.ha C).det ≠ 0 ∧
      JacobianDetails.peak L T.ha C ≤ (n:ℝ)^(2*Scales.hi w r i) ∧
      |Real.log (|(L.matrix T.ha C).det| / |(L.matrix T.ha D).det|)| ≤ δ := by
  obtain ⟨k₀,q⟩ := (Moments.removed (a:=0) u.first u.second u.compare
    (Pruning.upper w r i).2 (edge H T.size T.l.one e) (edge H T.size T.r.one e)).2.1 x x'
  obtain ⟨c,_,eq,_⟩ := WordDetails.attained T.l.positive (by norm_num : (0:ℝ) ≤ 2) T.ha
    (Repeat.regular (edge H T.size T.l.one e) T.l.zero (min_le_left ..))
    (Repeat.regular (edge H T.size T.r.one e) T.r.zero (min_le_right ..))
  unfold regularAt at q
  rw [eq] at q
  have fee := pay _ (JacobianDetails.attained T.ha D fit).1 old
  induction e using Sym2.inductionOn with
  | _ j l =>
    intro s hs
    rw [T.term_mk]
    obtain ⟨ok,y,b⟩ := OrdinaryDetails.insert_edge (quiet j l rfl) dyn fit reg
      (T.dominates _ _ (Twin.distinct mem)) k₀ (c:=c) (m:=(n:ℝ)^(-w.σ)) q fee.1 s hs
    exact ⟨ok,y.trans fee.2.1,b.trans fee.2.2⟩

end
end CoulombR12.StageDetails
