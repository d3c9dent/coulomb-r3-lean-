import CoulombR12.VelocityDetails.Charge
import CoulombR12.PaperPowers.Loss
import CoulombR12.PaperPowers.Later

/-! All three margins, directly from the paper's order of choosing the parameters. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.VelocityDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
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
open SimpleGraph PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

open VelocityTest (logOK Row radExp)
open Binned (Bound Near Pair near wt_le)
variable {N γ ν : ℝ}

open PaperPowers
variable {J₀ : ℕ} {d₂ τ b₀ e₀ ψ : ℝ}

theorem margin (a₀ : Earlier w J₀ ψ e₀) (later : Later w b₀ τ η ε γ d₂ e₀)
    (row : Row w.p ρ h) :
    Scales.maximum w < h ∧
    12*Scales.maximum w*w.g + 10*τ + 15*w.p.nu + charge w.g w.α < h-ρ := by
  have l := (PaperPowers.fine a₀).2.2.2.2.2.2
  have k := Scales.reserve w
  have dn : 0 ≤ (w.g:ℝ)*Scales.maximum w :=
    mul_nonneg (Nat.cast_nonneg _) ((Scales.bounds w 0 0).1.trans (Scales.bounds w 0 0).2.1).le
  have a := w.p.a_pos
  have c : charge w.g w.α < w.p.a/10^4 := by rw [w.p.a_eq]; exact a₀.alpha.cap
  have n : w.p.nu < w.p.a/100 := by rw [w.p.a_eq];exact w.p.hnu_lt
  constructor
  · linarith only [k,dn,n,row.floor,row.low,a]
  linarith only [c,l,n,later.le,row.low,row.floor,a]

theorem all_rows (a₀ : Earlier w J₀ ψ e₀) (later : Later w b₀ τ η ε γ d₂ e₀) :
    let cost := 12*Scales.maximum w*w.g + 10*τ + 15*w.p.nu + charge w.g w.α
    cost < w.p.lam-w.p.rho ∧ cost < w.p.sigma/2-w.p.rho ∧
    cost < w.p.lamStar-w.p.rhoStar :=
  ⟨(margin a₀ later (weight_row _)).2,(margin a₀ later (VelocityTest.dyadic _)).2,
    (margin a₀ later (VelocityTest.star _)).2⟩

end
end CoulombR12.VelocityDetails
