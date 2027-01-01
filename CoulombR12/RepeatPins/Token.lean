import CoulombR12.RepeatTree.Settle

/-! The oriented heavy token is fixed when the last ordinary pin varies. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)
open Reduction
open VelocityTest (name name_ne logOK keptSet)
open Seeds (Compatible graphOf internal)
variable {I₀ J₀ H : Full n} {a₀ : Specification.Route w H}
    {e₁ e₂ : Sym2 (Fin n)}
    (caps : 4*w.α < min A.κ (10*A.a))
    (ep : 0 < η)
open Primitive (full high)
open TreeVolume (Ed label)
variable {u z : Fin n} {C₀ : ℝ} {J : Full n} {l : ℕ} {y₁ r₁ : H.verts}
open TreeVolume hiding tagged
open Measured (times points)
open PinMoment (pin)
open RepeatTree (Test Alone Floor)
open Primitive (Signal Accurate)
open CommonPath (Fits)
open Unforced (grain)
open Comparison (Facts)
open Volume (tagged paired)
variable {j₀ j₁ : Ed a₀.q} {z₁ p₀ : PhasePoint} {o : Bool} {L₁ : Volume.Shell a₀.q}
    {g₁ : Ed a₀.q → RoughPin} {J₁ : Set PhasePoint}
    {x₀ y₀ z₀ : H.verts} {q₀ : RoughPin}
    (r₀ : Measured.Ready F w cal A Λ d M ε D Z v C₀ k b n J₁)
    (dat : Measured.Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      a₀.turn a₀.origin ∅ L₁ (times g₁) (points g₁ z₁) B hn hc)
    (δ₀ : w.δ' ≤ w.p.deltaStar) (term : Graph.Terminal w D Z n)
    (ok : MixedPins.room w cal A n)
    (low : ∀ j, -A.Tbar ≤ (g₁ j).1)
    (facts : Facts cal w A B) (acc : Accurate full F w A B)
    (ray : Rays.Ready F cal w A Λ M C n)
    (off : Interior.marks a₀ = ∅)

def orient (a₀ : Specification.Route w H) (j₀ : Ed a₀.q) (i : Fin n) (p : RoughPin) :=
  if (a₀.turn.child j₀).val = i then p else Kick.flip p

lemma orient_time (p : RoughPin) : (orient a₀ j₀ i p).1 = p.1 := by
  unfold orient;split <;> rfl

lemma names (a₀ : Specification.Route w H) (j₀ : Ed a₀.q) :
    label a₀.q j₀ = s((a₀.turn.child j₀).val,(a₀.turn.father j₀).val) := by
  rw [label,a₀.turn.names];rfl

include dat r₀ δ₀ term ok in
theorem token (e : label a₀.q j₀ = s(i,u)) (hi : high full B T A i u) :
    Kick.token B i u (g₁ j₀).1 = orient a₀ j₀ i (g₁ j₀) := by
  let y := a₀.turn.child j₀
  let x := a₀.turn.father j₀
  have m : s(y.val,x.val) = s(i,u) := (names a₀ j₀).symm.trans e
  have l : high full B T A y.val x.val := by
    rcases Sym2.eq_iff.mp m with q|q
    · rw [q.1,q.2];exact hi
    rw [q.1,q.2];exact ForceTree.reverse hi
  have k₁ : j₀.val ∈ a₀.q.order.forest.edgeSet := by
    rw [a₀.turn.names]
    exact MixedPins.forest r₀ dat δ₀ term ok
      (show (MixedPins.graph full T A B H).Adj y x from
        ⟨fun p => a₀.turn.ne j₀ (congrArg Subtype.val p),l⟩)
  have plain : ¬tagged a₀.F a₀.q j₀ := fun p =>
    MixedPins.mark_low dat r₀.regular.reg j₀ p l
  have np := mt (dat.real.pair_tag _) plain
  have z := dat.rel.kept j₀ k₁
  rw [TreeVolume.datum,ite_eq_right (fun p => np p.1)] at z
  have a : Kick.token B y x (g₁ j₀).1 = g₁ j₀ := Prod.ext rfl z.symm
  change (Kick.token B y.val x.val _ = _) at a
  unfold orient
  rcases Sym2.eq_iff.mp m with q|q
  · rw [ite_eq_left q.1]
    rw [q.1,q.2] at a;exact a
  have ne : y.val ≠ i := fun p => a₀.turn.ne j₀ (p.trans q.2.symm)
  rw [ite_eq_right ne]
  rw [q.1,q.2] at a
  exact (Kick.flip_token B u i _).symm.trans (congrArg Kick.flip a)

end
end CoulombR12.RepeatPins
