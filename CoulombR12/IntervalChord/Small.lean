import CoulombR12.IntervalChord.Remaining

/-! The smallness used in the chord argument follows from the existing interval reserves. -/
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

variable {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}
    (par : Integrals.Parameters F S w A c d₁ D₁ m M₀ G₂)
    (inp : Seeds.Inputs F w cal A Λ d ε D Z β v η k b)
    (hw : Returns.returnCondition W F.toDensity)
    (safe : ∀ᶠ n in atTop, Measured.safe F n (J₅ n))
    (ranked : Ranks.Enough r) (cheap : Seeds.affordable w v) (slack : ε < 9*θ)
    {l₅ : ℕ} (hl : l₅ ≤ w.g+1) (ls : IntervalEvent.Listed w Λ)
    (dp : 0 < D)
    (terms : IntervalCost.Terms w A p₀ θ v η τ d)

lemma scale : 0 < μ₁ ∧ 3*μ₁ ≤ 1/10000 := by
  norm_num [μ₁,Tree.μ₀,Tree.d₀,Fan.η]

include terms in
lemma small : Cuts.exponent A ≤ μ₁ ∧ 3*v ≤ μ₁ ∧ d ≤ 1/100000 := by
  have q := terms.marked
  unfold MarkCost.Margin at q
  have u := q.trans (min_le_right ..)
  unfold Interior.overhead Measured.loss at u
  have a : 0 ≤ allowance w p₀ := by
    have e := w.ha
    have l := p₀.chi_pos
    have t : 0 < p₀.lamStar := by linarith [p₀.hlamStar_lo,p₀.hlam_pos]
    unfold allowance Binned.extra
    positivity
  have z : 0 ≤ 24*v*(w.g:ℝ) := by have := terms.vp; positivity
  have r := Cuts.ep A
  have b := p₀.hlam_lt
  norm_num at b
  exact ⟨by linarith only [u,z,r,terms.vp,a,terms.tail,terms.pos],
    by linarith only [u,z,r,terms.vp,a,terms.tail,terms.pos],
    by linarith only [terms.low,b,p₀.hnu_lt]⟩

include inp terms in
lemma tiny : w.γ < μ₁ ∧ η ≤ μ₁ := by
  have h := (small terms).1
  unfold Cuts.exponent at h
  exact ⟨by linarith only [inp.std.reg.gamma,h,A.pp],
    by linarith only [inp.eta,inp.std.reg.fine,h,A.pp]⟩

end
end CoulombR12.IntervalChord
