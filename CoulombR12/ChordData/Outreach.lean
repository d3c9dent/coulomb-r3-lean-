import CoulombR12.ChordData.Sharp

/-! Preserve both distance and relative speed in the outreach conclusion on an arbitrary loose edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChordData
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Restoration (R Rp err distE)
open Restore (untouched Actual restFee)
open VelocityPath (Smooth errorFee gap)
open IntervalRemaining (Sparse)
open VelocityTest (code)
open Specification (Core)
variable {h : Anchor.Mount a₀} {u₀ u₁ : a₀.J.verts}
open Specification (twig Seat)
open Spread (actualLayout name_local loose)
open WindowTest (Ring)
variable {x₀ y₀ z₀ : a₀.J.verts} {U : Set a₀.J.verts}
open ChordFlight (PinsAt mem spoke_name spoke_adj idx_ne)
open IntervalVolume (Plain)
open CoulombR3.Section4.Marginal (Free)
open TreeVolume (here)
open VelocityTest (lag)
open RepeatPins (orient orient_time)
variable {x₁ : Free n} {w₀ : Monitor.Targets} {J₀ m₁ : ℕ} {G : SimpleGraph (Fin n)}
    {q e : RoughPin} {r D₁ C₁ : ℝ} {I₀ : Full n}

def Close (P : GroupSystem n) (i j : Fin n) :=
  ∃ t ∈ Icc 0 P.t₁, P.r i j t ≤ here n ∧
    P.r i j t * P.qScale i j t ≤ sharp n * floorV n

def Outreach (F : FlowData a σ) (A : Graph.Settings) (k₀ n : ℕ) :=
  ∀ {P : GroupSystem n} {G : SimpleGraph (Fin n)} {x : Free n},
      Strong.IsOrbit F.extended x.val P.t₁ P → Comparison.Grouped F k₀ P G →
      ∀ i j, i ≠ j → (n:ℝ)^(-Monitor.α₀) ≤ bulkWeight P σ A.A i j → Close P i j

lemma reaches (F : FlowData a σ) (A : Graph.Settings) (k₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, Outreach F A k₀ n := by
  obtain ⟨n₀,q,e⟩ := Fan.fan_physical_present_hit.{0} F.base A.A A.ap k₀
  have eq : Monitor.α₀ = Fan.α₀ := by norm_num [Fan.α₀,Fan.β₀,Fan.γ₀,Monitor.α₀]
  filter_upwards [eventually_ge_atTop n₀] with n hn P H x w g i j ne k
  rw [eq] at k
  obtain ⟨t,ht,h⟩ := e hn (S:=trial F.extended n) (G:=H) (ω:=x.val) w g i j ne k
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact ⟨t,ht,TreeVolume.small_dist P i j t nn (h.trans (weaker nn)),h.trans (strong nn)⟩

variable (tr : Monitor.Stopped F w A D Z Λ w₀ hn hc x₁)
    (sp : Sparse F A a₀ hn hc (label a₀.q h.slot.val) χ Monitor.α₀)

include tr sp in
lemma chord (hit : Outreach F A J₀ n) (groups : Comparison.Grouped F J₀ P G)
    (e : loose a₀ (x₀,y₀)) : Close P (code a₀ x₀) (code a₀ y₀) := by
  have m : s(code a₀ x₀,code a₀ y₀) ∈ (graphOf a₀).edgeSet := by
    rw [graphOf,SimpleGraph.Subgraph.edgeSet_map]
    exact ⟨s(x₀.val,y₀.val),e.1,rfl⟩
  have u := sp.present _ m (fun r => e.out ⟨_,r.symm⟩) (WindowTest.loose_cycle e)
  apply hit tr.orbit groups _ _ e.ne
  change _ ≤ bulkWeight P F.base.T A.A (code a₀ x₀) (code a₀ y₀)
  rw [Graph.reads tr.setup.toSetup (B:=F.base) tr.first.mem.2 A hn hc _ _ e.ne]
  exact u

end
end CoulombR12.ChordData
