import CoulombR12.CycleBins.Tally

/-! Direct and changed omitted clocks are paid out of the same integrated comparison tests. -/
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

include pay info caps full ep g ch in
theorem dominated (h : Good x₁ pair θ τ s) :
    let f := tally F ch D₀ v η θ τ Q₁ k x₁.record
    x₁.cost * normAt x₁ pair s ≤ f s ∨ x₁.cost ≤ ∫⁻ t, f t := by
  by_cases e : normAt x₁ pair s = 0
  · left;rw [e,mul_zero]; exact bot_le
  obtain ⟨p,χ,rfl,r⟩ := h e
  have h := CycleActual.shot info x₁ ch r.ok.time.2 g.setup.sample e
  obtain ⟨i,m⟩ := locate pay info x₁ ch r.ok h
    (tol_pos g.setup.sample.one χ τ).le (le_one r.small g.data.positive g.setup.sample.one)
    r.lo g.top
  rcases hit pay info caps full ep x₁ g ch r h m with y|y
  · exact Or.inl (y.trans (part ch i _ _))
  exact Or.inr (y.trans (lintegral_mono (part ch i _)))

def Change (x : Point obs cal d M ε v η k b a₀) (pair : a₀.J.verts × a₀.J.verts)
    (θ τ : ℝ) :=
  ∃ G : Set ℝ, MeasurableSet G ∧ power n (-τ) ≤ (∫⁻ s in G, normAt x pair s) ∧
    ∀ s ∈ G, Good x pair θ τ s

def Takes (x : Point obs cal d M ε v η k b a₀) (pair : a₀.J.verts × a₀.J.verts)
    (θ τ : ℝ) :=
  Good x pair θ τ (date x pair) ∨ Change x pair θ τ

lemma reserve (h : 0 < (n:ℝ)) : power n τ * power n (-τ) = 1 := by
  rw [←power_plus h,add_neg_cancel,FirstEquality.power_zero]

lemma repay {f ρ : ℝ → ℝ≥0∞} (m : Measurable ρ)
    (h : 0 < (n:ℝ)) (u : 1 ≤ power n τ) {G : Set ℝ} (mg : MeasurableSet G)
    (d : power n (-τ) ≤ ∫⁻ s in G, ρ s)
    (g : ∀ s ∈ G, κ*ρ s ≤ f s ∨ κ ≤ ∫⁻ r, f r) :
    κ ≤ power n τ * ∫⁻ r, f r := by
  by_cases b : κ ≤ ∫⁻ r, f r
  · exact b.trans (le_mul_of_one_le_left bot_le u)
  have a : κ * (∫⁻ s in G, ρ s) ≤ ∫⁻ s, f s := by
    rw [←lintegral_const_mul _ m]
    exact (setLIntegral_mono' mg (fun s a => (g s a).resolve_right b)).trans
      (setLIntegral_le_lintegral ..)
  refine le_trans ?_ (mul_le_mul' le_rfl ((mul_le_mul' le_rfl d).trans a))
  rw [mul_left_comm,reserve h,mul_one]

end
end CoulombR12.CycleBins
