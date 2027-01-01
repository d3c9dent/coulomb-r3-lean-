import CoulombR12.BridgeEstimates.Result

/-! The maximum in eq:compareroot is attained. Its explicit coefficient is independent of N, the two samples and their endpoints. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.BridgeEstimates
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration B} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}
open Restore
open FixedCoordinates (Prefix Prepared Measurements)
set_option maxRecDepth 4096

def errors (H : Full n) (P Q : GroupSystem n) : Set ℝ :=
  {y | ∃ i : H.verts, ∃ t ∈ Icc (0:ℝ) (min P.t₁ Q.t₁),
    ‖P.x i.val t - Q.x i.val t‖ + ‖P.v i.val t - Q.v i.val t‖ = y}

theorem attained (T : Twin P Q) (x : H.verts) (h : Held P Q H Y) :
    IsGreatest (errors H P Q) (sSup (errors H P Q)) ∧ sSup (errors H P Q) ≤ Y := by
  obtain ⟨R,_,le,i,t,ht,eq⟩ := Restoration.maximum T x
  have g : IsGreatest (errors H P Q) R := by
    refine ⟨⟨i,t,ht,eq⟩,?_⟩
    rintro y ⟨j,s,hs,rfl⟩
    exact le j s hs
  rw [g.csSup_eq]
  exact ⟨g,eq ▸ h i t ht⟩

def Accuracy (w : Coordinates.Range) (B : VlasovBackground) (Z v C : ℝ)
    (k b : ℕ) (H : Full n) (P Q : GroupSystem n) : Prop :=
  let L := finalCost w B Z k b (4*C) 0
  let Y := sSup (errors H P Q)
  0 < L ∧ IsGreatest (errors H P Q) Y ∧ Y ≤ L*boxScaleP0 n v

theorem accuracy (T : Twin P Q) (x : H.verts) (cc : 0 ≤ C)
    (result : Result w B Z v C k b r H P Q) :
    Accuracy w B Z v C k b H P Q :=
  ⟨final_pos w B Z k b (by positivity : 0 ≤ 4*C) le_rfl,attained T x result.1⟩

end
end CoulombR12.BridgeEstimates
