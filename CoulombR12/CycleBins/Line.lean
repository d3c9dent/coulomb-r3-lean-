import CoulombR12.CycleBins.Rates

/-! Each valid grid row cancels exactly one inverse span in the integrated estimate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleBins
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
    {x y z₅ : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Returns (Weights Threshold returnCondition)
open Comparison (monitor)
open CoulombR12.Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}

open CoulombR12.Tree (μ₀ μ₁)
open Monitor (α₀)
open SimpleGraph
open PairStage (Funded Captured)
open Flight (adjusted)
open Seeds (Compatible Test)
open Interior (marks)
open Admission (ready Active)
open Allocation (Issued)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    {i₁ i₂ : ℕ} {E : Finset (Sym2 (Fin n))}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open ChordSection (Info)
open ChordReturn (scales)
open Passages (cell cell_spec)
open CycleStage (Entry)
open FirstEquality (Known Fixed mem_label fixed_edge)
open TreeVolume (project)
open Admission (Eligible)
open Reduction.Blocks (embedEdge)
open Spread (removed onEdges)
variable {p : Pins.Times n} {B : VlasovBackground} {l₀ : Sym2 (Fin n) → LocalEdge P}
    {j₀ : Sym2 (Fin n)} {J₀ : Pins.Request n} {Y₀ : Set (X × Pins.Times n)}
open CycleDates (Found dates domain keys)
open Interior (innerLaw)
open RootMove (Space recorded)
open TreeVolume (pack Config)
open Restriction (localCost)
open Specification (Seat)
open Selection (decode)
variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
  {K K₁ K₂ κ : ℝ≥0∞} {ι : Type} [Fintype ι]
open CycleBill (Point Bound)
open Specification (omittedIntegral stitch probabilities project_stitch)
open FirstEquality (Rest)
variable {u u₁ u₂ : Point obs cal d M ε v η k b a₀ → Prop}
    (pay : Seeds.Panel F S w cal A Λ β d M ε D Z c d₁ D₁ v 1 C 1 η k b m r M₀ J₁ obs)
    (info : Info obs cal d M ε v η μ₁ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
    (caps : 4*w.α < min A.κ (10*A.a))
    (full : lim w.g k η ≤ b)
    (pr : Successive.Proper a₀.q.order)
open Specification (Core twig)
open Spread (actualLayout record loose side spread)
open TreeVolume (pinLaw integrate infR spanR)
open CycleChance (Cover normal)
variable {pair : a₀.J.verts × a₀.J.verts} {G₀ R Q₁ L₀ Y ξ δ₁ p₀ q₀ : ℝ}
  {D₀ : Set PhasePoint} {l : ℕ}
  (ep : 0 < η) (z : Entry obs cal ε η k a₀)
open CycleSeat (chart ring view radius factor)
open TreeVolume (actual rate samplePin motion_true phaseDiff)
open Restoration (castPin)
open VelocityTest (code)
open Spread (wave)
variable (x₁ : Point obs cal d M ε v η k b a₀)
    {u₀ v₀ : a₀.J.verts} {p₁ q₁ Y₁ Y₂ : ℝ}
open CycleActual (snap date tree_date date_ok)
open CycleVisit (coast seeds)
open CycleShift (sep Aligned NearPath Tame Follows)
open TreeVolume (lost truth datum)
open VelocityTest (place rootAt)
open Spread (stem)
variable {j₁ : Core a₀.q a₀.J}
open TreeVolume (Down)
open Specification (twig_parent)
open CycleAlign (start dev Room)
open VelocityPath (Controlled Smooth errorFee)
open VelocityTest (radExp)
open Specification (insideCost)
open CycleShift (amp)
open Marks (raw)
open CycleActual (Shot pos vel)
variable {U : ℝ}
open CycleActual (Slot normAt fee)
open CycleGuide (Data Light Safe tol mult Localized tol_pos)
open Spread (Bin bin tall)
open CycleSeat (watch ticket)
open CycleChance (chance)
variable {i₀ : ℕ}

variable (g : Funds F S w A τ R Q₁ ξ v η k n D₀)
    (ch : loose a₀ pair) {i₃ : Grid n}

def line (F : FlowData a σ) (ch : loose a₀ pair) (D₀ : Set PhasePoint) (v η θ τ Q₁ : ℝ)
    (k : ℕ) (i : Grid n) (y : Space a₀) (s : ℝ) :=
  if Ok F w (degree w k η) Q₁ i then
    ENNReal.ofReal (gap i) * allowance a₀ v θ τ *
      watch F ch D₀ 6 (gap i) (px F w (degree w k η) i) (qx F w (degree w k η) i) y s
  else 0

include g ch in
lemma line_m (i : Grid n) :
    Measurable (uncurry (line F ch D₀ v η θ τ Q₁ k i)) := by
  by_cases t : Ok F w (degree w k η) Q₁ i
  · simp only [line,t,ite_true,uncurry_def]
    exact measurable_const.mul (CycleSeat.watch_m F ch (g.setup.data _ t.1.1 t.1.2).m)
  simp only [line,t,ite_false,uncurry_def]
  exact measurable_const

include g ch z in
lemma line_cost (i : Grid n) :
    (∫⁻ y, ∫⁻ s, line F ch D₀ v η θ τ Q₁ k i y s ∂volume
      ∂innerLaw (laws w cal A v L a₀.F) (internal a₀)) ≤
      allowance a₀ v θ τ * ticket F w A 6 R Q₁ ξ η k n := by
  by_cases t : Ok F w (degree w k η) Q₁ i
  swap
  · simp [line,t]
  let f := watch F ch D₀ 6 (gap i) (px F w (degree w k η) i) (qx F w (degree w k η) i)
  have fm : Measurable (uncurry f) := CycleSeat.watch_m F ch (g.setup.data _ t.1.1 t.1.2).m
  have ms (y) : Measurable (f y) := fm.comp (measurable_const.prodMk measurable_id)
  simp only [line,ite_eq_left t]
  change (∫⁻ y, ∫⁻ s, ENNReal.ofReal (gap i) * allowance a₀ v θ τ * f y s ∂volume
      ∂innerLaw _ _) ≤ _
  simp_rw [lintegral_const_mul _ (ms _)]
  have l : Measurable fun y => ∫⁻ s, f y s := fm.lintegral_prod_right'
  rw [lintegral_const_mul _ l]
  refine (mul_le_mul' le_rfl (CycleSeat.expected z ch g.setup t.1.1 t.1.2 t.2)).trans_eq ?_
  rw [show ENNReal.ofReal (gap i) * allowance a₀ v θ τ * (ticket F w A 6 R Q₁ ξ η k n * ENNReal.ofReal (gap i)⁻¹) =
    (ENNReal.ofReal (gap i) * ENNReal.ofReal (gap i)⁻¹) *
      (allowance a₀ v θ τ * ticket F w A 6 R Q₁ ξ η k n) from by ring,
    ←ENNReal.ofReal_mul t.1.1.le,mul_inv_cancel₀ t.1.1.ne',ENNReal.ofReal_one,one_mul]

end
end CoulombR12.CycleBins
