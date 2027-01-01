import CoulombR12.CycleAlign.Forest

/-! Scale and bulk hypotheses for comparison with the free field throughout an enlarged graph. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleGuide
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

def cost (F : FlowData a σ) (w : Coordinates.Range) (l : ℕ) :=
  amp F ^ l * (2+errorFee F w)

structure Data (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (w : Coordinates.Range) (A : Graph.Settings) (τ : ℝ) (l n : ℕ)
    (K : Set PhasePoint) : Prop where
  positive : 0 < τ
  short : a ≤ Local.localTime F.toDensity.M/4
  travel : cost F w l ≤ (n:ℝ)^(τ/2)
  close : ∀ z ∈ Initial.inner F S n, ∀ y, Dist.dist y z ≤ (n:ℝ)^(-τ/2) → y ∈ K
  clean : ∀ {P : GroupSystem n} {w₀ : Targets} {D Z : ℝ} {Λ : Finset ℝ}
      {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n},
      Stopped F w A D Z Λ w₀ hn hc x →
      Graph.Start F.base w w.c A.ψ (trial F.extended n) x.val →
      w.δ' ≤ w.p.deltaStar → Graph.Terminal w D Z n → Controlled F w A τ P

def Safe (a₀ : Specification.Route w H) (v χ : ℝ) :=
  insideCost a₀.q a₀.J = 0 ∨ 6*v ≤ χ

def tol (n : ℕ) (χ τ : ℝ) := raw n (χ/2+τ)

def Light (x₁ : Point obs cal d M ε v η k b a₀) (χ : ℝ) :=
  Binned.Small (graphOf a₀) x₁.wt χ

include obs in
lemma n1 : 1 ≤ (n:ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 3) obs.hn)

lemma tol_pos (hn : 1 ≤ (n:ℝ)) (χ τ : ℝ) : 0 < tol n χ τ :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) _

variable (g : Data F S w A τ (lim w.g k η+1) n D₀)
include g obs in
lemma pin (j : Core a₀.q a₀.J) (h : lost a₀.q j.val) (m : Safe a₀ v χ) :
    2*boxScaleP0 n v ≤ 2*(n:ℝ)^radExp χ τ := by
  have np := zero_lt_one.trans_le (n1 (obs:=obs))
  have p : 0 < insideCost a₀.q a₀.J := Finset.card_pos.mpr
    ⟨j.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,j.property⟩⟩
  have s : 6*v ≤ χ := m.resolve_left p.ne'
  rw [boxScaleP0,←Real.rpow_add np]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (n1 (obs:=obs))
    (by unfold radExp; linarith only [s,g.positive])) (by norm_num)

end
end CoulombR12.CycleGuide
