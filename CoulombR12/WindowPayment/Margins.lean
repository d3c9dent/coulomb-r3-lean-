import CoulombR12.WindowPayment.Chord
import CoulombR12.PaperPowers.Later

/-! The two cyclic estimates, the tree estimate and the time band comparison at every listed index. Retain the full 12 d n_A power for either bridge exponent. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WindowPayment
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates Sync
open Passages Passages.Angles Reduction
open TreeVolume (Ed label)
open FirstEquality (power power_plus power_le)
open Seeds (Compatible internal graphOf)
open VelocityTest (name keptSet)
open Flight (adjusted)
open IntervalEvent (Hit Duo)
open IntervalTail (Costs span)
open IntervalDetails (charge)
open IntervalDecision (Heavy)
open CoulombR12.Tree (μ₁)
open CoulombR3.Section4.Marginal (Free)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {n k : ℕ} {a σ D Z d M C ε N β χ ρ δ τ v Q G q R : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {H : Full n} {Λ : Finset ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {F : FlowData a σ}
    {cal : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {η : ℝ} {I₀ : Full n} {a₀ : Specification.Route w H}
    {l : Ed a₀.q} {s₁ s₂ : ℝ} {e f : LocalEdge P} {p : LocalTestParams}
    (tr : Monitor.Stopped F w A D Z Λ z₀ hn hc x₀)
    (reg : Dates.Ready cal A w.p Λ d M P)
    (hit : Hit F A p s₁ s₂ e) (cost : Costs cal A p P.N)
    (left : label a₀.q l = name e) (ml : l ∈ internal a₀)
    (off : ¬Marks.marked F.base A.ψ e)
    (plain : ¬Marks.marked F.base A.ψ f)
    (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (pair : Duo F w A β η k hn hc e f I₀ (graphOf a₀))
    (co : Compatible w F.base A β k hn hc a₀)

open PaperPowers
open Scales (params levels)
variable {J₀ i : ℕ} {ψ ζ b γ d₂ : ℝ}
    (h : Earlier w J₀ ψ ζ) (t : Later w b τ η ε γ d₂ ζ)

include h t in
theorem star : w.ζ < μ₁ ∧ w.p.lamStar < μ₁/1000 := by
  have x := (morepowers h t).1.trans_le (min_le_left ..)
  have m : 1 ≤ ((w.g:ℝ)+1)^2 := one_le_pow₀ (by simp)
  have n : 0 < max w.ζ w.p.lamStar := lt_of_lt_of_le (by linarith only [w.hz,w.p.hlam_pos]) (le_max_left ..)
  have y := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 10^6) m) n.le) x
  constructor <;> linarith only [y,n,le_max_left w.ζ w.p.lamStar,le_max_right w.ζ w.p.lamStar]

include h t in
theorem bills (i : ℕ) (a : d = Scales.maximum w ∨ d = 2*w.p.lam) (sub : G ≤ w.g) :
    quickPower w (params w i) < -1 - 10*τ - 12*d*G ∧
    slowPower w (params w i) < -1 - 10*τ - 12*d*G := by
  have y := (both_losses h t.le a).1
  have nu := Scales.at_most w i
  have x := mul_le_mul_of_nonneg_left sub
    (show 0 ≤ 12*d by positivity [AnglePayment.bridges h a])
  have z : 0 ≤ 100*(w.g:ℝ)*theta J₀ ψ := by unfold theta; positivity [h.marks.pos]
  have u : μ₁ ≤ Fan.η/1000 := by norm_num [Tree.μ₁,Tree.μ₀,Tree.d₀,Fan.η]
  rw [quickPower,slowPower,min_eq_right PaperPowers.room.2.1]
  change -1+14*(levels w i/1000) + w.p.lamStar + TwoWeights.loss w + 15*w.p.nu - μ₁ <
      -1 - 10*τ - 12*d*G ∧
    -1+14*(levels w i/1000) + w.p.lamStar + TwoWeights.loss w + 60*w.p.nu - Fan.η/1000 <
      -1 - 10*τ - 12*d*G
  unfold TwoWeights.loss
  constructor <;> linarith only [x,y,z,u,nu,t.pos,h.level.decay,h.level.pos,(star h t).2]

include t in
theorem tree (idx : i ≤ w.g+1) :
    -1+14*(params w i).chi - (params w i).nu < -1 - 10*τ ∧ d₂ < (params w i).nu := by
  have g := t.bound
  norm_num at g
  have u := (Scales.mono w).antitone idx
  change -1+14*(levels w i/1000) - levels w i < -1 - 10*τ ∧ d₂ < levels w i
  constructor <;> linarith only [g,u,min_le_right b (levels w (w.g+1)),t.pos,t.du,t.small]

end
end CoulombR12.WindowPayment
