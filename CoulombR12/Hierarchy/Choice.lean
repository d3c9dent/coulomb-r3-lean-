import CoulombR12.Returns.Selected
import CoulombR12.Hierarchy.Late

/-! Discharge the common graph margins before specifying the graph coefficient. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Hierarchy
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat Passages Passages.Angles
open Returns (Weights Threshold Admissible returnCondition)
open Comparison (monitor)
open CoulombR12.Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
open CoulombR12.Tree (μ₀ μ₁ d₀)
open Monitor (α₀)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b m r M₀ : ℕ} {a M d Z D v σ ε η χ β τ c d₁ D₁ θ e : ℝ}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {F : FlowData a σ} {cal : Calibration F.base}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}
variable {ψ x : ℝ}
open Scales (levels)
open VelocityTest (Row)
open Interior (overhead)

/-- The small coefficient can meet any later tree threshold without changing
the angular calibration, the table of tests or the fan rank bound. -/
lemma choose (p : Coarse w ψ r M₀) (h : Fine w τ ε)
    (slow : Graph.inflation F.base ψ ≤ Initial.ud/4) (steps : 300 ≤ k)
    (x : ℝ) (xp : 0 < x) :
    ∃ A : Graph.Settings, A.A ≤ x ∧ Budget.Late F w cal A w.p.nu ∧ Seeds.Room w A ∧
      Assembly.Terms w A (list w) τ w.p.nu τ τ τ ε k r M₀ ∧ Initial.limits F w A := by
  let A : Graph.Settings := ⟨x,a,ψ,cal.tol,w.ζ,α₀/2,w.p.a,xp,F.ha,p.pos,cal.ep⟩
  have u : Link w A := ⟨rfl,rfl,rfl⟩
  have cp : Coarse w A.ψ r M₀ := p
  exact ⟨A,le_rfl,late cp h u rfl rfl slow,(tests cp u).1,terms cp h u steps,limits cp u slow⟩

theorem solve
    (uniform₀ : ∀ (w : Coordinates.Range) (A : Graph.Settings), Initial.fineMark A.ψ →
      ∃ (S : Threshold W (Initial.law F.extended)) (c d D : ℝ) (m : ℕ)
        (G : ∀ n, Set (State n)), Integrals.Parameters F S w A c d D m M₀ G)
    (hw : Admissible W F.toDensity) (short : a ≤ Local.localTime F.toDensity.M/4)
    (ranked : Ranks.Enough r)
    (p : Coarse w ψ r M₀) (h : Fine w τ ε)
    (slow : Graph.inflation F.base ψ ≤ Initial.ud/4) (steps : 300 ≤ k)
    (ti : Scales.Tiny w ε) (rows : Pruning.Tests w β k)
    (small : w.β ≤ Fan.β₀/4000) (gamma : w.γ < Scales.maximum w)
    (dp : 0 < D) (du : D ≤ 1) (cut : D < selectionCut29 ε) (cc : 5+4/D^2 ≤ w.C)
    (q : High F.extended (fun _ => Initial.tested F.extended w.β w.γ w.c))
    (hd : w.δ < e) (hg : 4*w.γ < e)
    : Rates.Proposition F e := by
  obtain ⟨cal,supply⟩ := Calibration.exists_uniform.{0} F.base w.β
  have early : Budget.Early F w cal (list w) τ ε β k :=
    ⟨ti,p.delta,supply,slots h,by linarith only [h.nu,p.fine,p.first,mu.2.2.2.1,mu.2.2.2.2.1],
      small,rows,gamma,p.rank,by linarith only [h.slack,h.nu,p.fine,p.first]⟩
  exact Assembly.run (θ:=τ) (τ:=τ) (v:=w.p.nu) uniform₀ hw short ranked early h.tp h.nu
    p.size dp du cut cc q hd hg (choose p h slow steps)

end
end CoulombR12.Hierarchy
