import CoulombR12.CycleGuide.Meet

/-! A three-dimensional dyadic grid for span, position and velocity. -/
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

abbrev Grid (n : ℕ) := Bin n × Bin n × Bin n
abbrev gap (i : Grid n) := bin n i.1
abbrev xbin (i : Grid n) := bin n i.2.1
abbrev vbin (i : Grid n) := bin n i.2.2
abbrev px (F : FlowData a σ) (w : Coordinates.Range) (l : ℕ) (i : Grid n) :=
  16*mult F w l*xbin i
abbrev qx (F : FlowData a σ) (w : Coordinates.Range) (l : ℕ) (i : Grid n) :=
  mult F w l*vbin i

def radiusMax (F : FlowData a σ) (w : Coordinates.Range) (l : ℕ) :=
  16*mult F w l*(tall (radius F w)+1)

def Ok (F : FlowData a σ) (w : Coordinates.Range) (l : ℕ) (Q : ℝ) (i : Grid n) :=
  (0 < gap i ∧ gap i ≤ 1) ∧ CycleRate.Fits n Q (px F w l i) (qx F w l i)

lemma large (F : FlowData a σ) (w : Coordinates.Range) (l : ℕ) :
    1 ≤ mult F w l := (CycleGuide.one ..).trans (CycleVisit.grow _ (CycleGuide.one ..))

lemma fits {i : Grid n} (x : Localized x₁ pair p (gap i) U (xbin i) (vbin i))
    (h : Shot x₁ pair (p (side a₀ pair))) (um : U ≤ 1)
    (top : radiusMax F w l ≤ Q₁) : Ok F w l Q₁ i := by
  have b := large F w l
  have bp := zero_lt_one.trans_le b
  have t : 0 ≤ tall (radius F w) := by unfold tall; positivity
  have d : 1 ≤ 16*mult F w l := by linarith
  have v : xbin i ≤ tall (radius F w)+1 :=
    x.p₁.trans (max_le (by linarith [h.ph]) (by
      have := mul_le_mul_of_nonneg_left um x.dp.le
      linarith [x.ds]))
  have e : vbin i ≤ tall (radius F w)+1 := x.q₁.trans (add_le_add h.qh um)
  have pp := x.up
  have vp := x.vp
  refine ⟨⟨x.dp,x.ds⟩,?_,(mul_le_mul_of_nonneg_left v (by positivity)).trans top,
    by unfold px; positivity,by unfold qx; positivity,?_⟩
  · exact h.pl.trans (((le_max_left ..).trans x.p₂).trans
      (mul_le_mul_of_nonneg_right (by linarith) x.up.le))
  exact (mul_le_mul (by linarith : mult F w l ≤ 16*mult F w l) e vp.le
    (by positivity)).trans top

end
end CoulombR12.CycleBins
