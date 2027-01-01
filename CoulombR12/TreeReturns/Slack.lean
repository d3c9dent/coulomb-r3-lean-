import CoulombR12.TreeReturns.Height
import CoulombR12.PaperPowers.Later

/-! Verify simultaneous slack for the manuscript's two tree rows and the remaining single large edge. The large height at the central pin is uniform. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TreeReturns
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open Asymptotics
open CoulombR12.Tree (μ₁)
open Returns.Chart (multiplier)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n J₀ : ℕ} {N a b x y v τ ξ δ j h r R L K C β ψ T Tbar A ℓ Q G M ε : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {w : Coordinates.Range}

open PaperPowers
variable {η ζ γ d₂ : ℝ}
    (prev : Earlier w J₀ ψ ζ) (t : Later w b τ η ε γ d₂ ζ)

include prev t in
theorem slack :
    0 < ψ/2 ∧ τ < (ψ/2)/100 ∧
    w.p.deltaStar < ψ/1000/100 ∧ τ < ψ/1000/100 ∧
    -1-ψ/1000/8+w.p.deltaStar < -1-10*τ ∧
    -1-(ψ/2)/40+w.p.deltaStar < -1-10*τ ∧
    -1-(ψ/2)/20+4*τ+w.p.deltaStar < -1-10*τ ∧
    -1-(ψ/2)/10+5*w.p.deltaStar/4 < -1-10*τ ∧
    4*(ψ/2)/5+w.p.deltaStar ≤ ψ/2-w.p.deltaStar-(ψ/2)/10 := by
  have p := prev.marks.pos
  have k := (PaperPowers.fine prev).2.1
  have s := t.le.trans_lt prev.level.mark
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [p,k,s]

theorem tree_pin {B : VlasovBackground} (cal : Calibration B) (S : Graph.Settings) (vp : 0 < v) :
    ∀ᶠ N : ℝ in atTop, ∀ {n : ℕ} {P : GroupSystem n} {e : LocalEdge P} {x : ℝ},
      P.N = N → cal.Applies e → N^x ≤ 2*Dates.mass B S e → N^(-(v/10)) ≤ e.initialScale →
      v-v/100 ≤ x → N^(4*v/5) ≤ primary e := by
  filter_upwards [tall cal S (show 0 < v/100 by positivity)] with
    N ok n P e x np i l sp u
  exact ok np i l sp (by linarith)

end
end CoulombR12.TreeReturns
