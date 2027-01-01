import CoulombR12.IntervalChord.Capture

/-! Sum over the retained edge of the anchor, without selecting new tests for the continuum of hit times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalChord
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
open VelocityTest (code)
open ChordFlight (mem idx_ne distinct Quiet Same Near)
open ChordData (signed)
open IntervalVolume (Plain)
open AnchorMeasure (allows)
open Returns (Weights Threshold)
open Spread (loose)
variable {h : Anchor.Mount a₀} {x₀ y₀ z₀ : a₀.J.verts} {U : Set a₀.J.verts}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {J₀ m : ℕ} {c d₁ D₁ : ℝ} {chk : Comparison.Check F S c d₁ D₁ 0 n}

    {X : Set (State n)}
    {obs : Monitor.Observation F w A D Z Λ (Comparison.monitor F S c d₁ D₁ m n) β X}
    {T₁ : Set (X × Pins.Times n)} {u : MeasurableSet T₁}
    {r M₀ : ℕ} {θ V : ℝ} {p₀ : LocalTestParams}
open Reduction (lim)
open IntervalMarks (allowance)
open IntervalRemaining (Slow)
open IntervalPermit (Entry)
open IntervalPool (limit)
open IntervalPrice (region charge)
open Admission (witnesses extract origin Sources Eligible)
open ChordSection (Info restricted zone)
open CoulombR12.Tree (μ₁)
open Monitor (α₀)
open Seeds (Test)
open Allocation (Issued)
open Selection (decode)
open VelocityTest (name)
variable (fr : IntervalCost.Frame F S w cal A Λ β d M ε D Z c d₁ D₁ v C θ η τ k b m r M₀ J₁ obs p₀)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (box : AnchorMeasure.ReadyBox F w Z k (b+1) n μ₁)
    (cash : ChordSection.fee F w cal A n ≤ power n (p₀.nu/4))
    (c₀ : Entry obs ε η k a₀ p₀ V)
    (slow : Slow c₀ μ₁ α₀ h.slot.val)
    (acc : Eligible obs cal d M ε k (b+1) a₀ false u)
    (inside : T₁ ⊆ zone obs d M ε η μ₁ k (b+1) h)

def budget (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) (k : ℕ) (η : ℝ) :=
  (lim w.g k η:ℝ≥0∞)*limit w B A k η

lemma finite (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) (k : ℕ) (η : ℝ) :
    budget w B A k η ≠ ⊤ := by unfold budget limit;finiteness

include fr info box cash in
theorem remaining : IntervalCost.Remaining obs d M ε θ v η C k b p₀ (budget w F.base A k η) := by
  intro H a₀ W
  by_cases has : ∃ (z : Entry obs ε η k a₀ p₀ W) (j : Ed a₀.q), Slow z μ₁ α₀ j
  · obtain ⟨z,_,_⟩ := has
    let I := internal a₀
    let goal := fun i : ↥I => fun V => ∀ z : Entry obs ε η k a₀ p₀ W,
      Slow z μ₁ α₀ i.val → z.paid d M v b V
    let avail := fun i : ↥I => ∃ z : Entry obs ε η k a₀ p₀ W, Slow z μ₁ α₀ i.val
    have h (i : ↥I) (a : avail i) :
        ∃ V, Issued obs M ε Z v C θ η k b (limit w F.base A k η) V ∧ goal i V := by
      obtain ⟨x,h⟩ := a
      obtain ⟨h₀,e⟩ := ChordFlight.mount h.mem
      unfold goal
      rw [←e] at h ⊢
      exact issued fr info box cash x h
    have s : (Fintype.card (↥I):ℝ≥0∞) ≤ lim w.g k η := by
      rw [Fintype.card_coe]; exact_mod_cast Seeds.size z.small
    obtain ⟨V,a,_,t⟩ := IntervalPool.alternatives fr.pay goal avail h (mul_le_mul_left s _)
    refine ⟨V,a,?_⟩
    intro c j p
    obtain ⟨U,sub,g⟩ := t ⟨j,p.mem⟩ ⟨c,p⟩
    obtain ⟨u,m,r⟩ := g c p
    exact ⟨u,sub m,r⟩
  obtain ⟨u,h⟩ := IntervalPool.idle fr.pay a₀ θ
  exact ⟨{u},h.more bot_le,fun c j v => (has ⟨c,j,v⟩).elim⟩

end
end CoulombR12.IntervalChord
