import CoulombR12.CycleBins.Grid

/-! Dyadic localization at a valid clock, including replacements on the selected chord. -/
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

include pay info in
lemma length (ch : loose a₀ pair) (r : Slot x₁ pair p) : spread a₀ p pair ≤ 2 := by
  have z : 0 ≤ spread a₀ p pair := Spread.width_nn ..
  have h := CycleActual.live pay info x₁ (δ₁:=spread a₀ p pair/2) ch r
    (by linarith) (by linarith)
  linarith only [h.size,F.hT,F.haT]

include pay info in
theorem locate (ch : loose a₀ pair) (r : Slot x₁ pair p)
    (h : Shot x₁ pair (p (side a₀ pair))) (u : 0 ≤ U) (um : U ≤ 1)
    (lo : 2*(n:ℝ)^(-3:ℝ) ≤ spread a₀ p pair)
    (top : tall (radius F w)+1 ≤ (n:ℝ)^(3:ℝ)) :
    ∃ i : Grid n, Localized x₁ pair p (gap i) U (xbin i) (vbin i) := by
  have np := CycleGuide.n1 (obs:=obs)
  have a := zero_lt_one.trans_le np
  have side₁ := length pay info x₁ ch r
  have y := Real.one_le_rpow np (by norm_num : (0:ℝ) ≤ 3)
  obtain ⟨i,il,iu⟩ := Spread.locate np (show Spread.Limited n (spread a₀ p pair/2)
    from ⟨by linarith,by linarith⟩)
  have d := Spread.bin_pos a i
  have ds : bin n i ≤ 1 := by linarith
  have tr : 0 ≤ tall (radius F w) := by unfold tall; positivity
  obtain ⟨j,jl,ju⟩ := Spread.locate np (show Spread.Limited n
    (max (pos x₁ pair (p (side a₀ pair))) (bin n i*U)) from
    ⟨h.pl.trans (le_max_left ..),max_le (by linarith [h.ph])
      (by linarith [mul_le_mul_of_nonneg_left um d.le])⟩)
  obtain ⟨k,kl,ku⟩ := Spread.locate np (show Spread.Limited n
    (vel x₁ pair (p (side a₀ pair))+U) from
    ⟨(Real.rpow_le_rpow_of_exponent_le np (by norm_num : (-3:ℝ) ≤ -(1/3:ℝ))).trans
      (h.ql.trans (le_add_of_nonneg_right u)),by linarith [h.qh]⟩)
  exact ⟨⟨i,j,k⟩,d,ds,show 2*bin _ i ≤ _ by linarith,show _ ≤ 4*bin _ i by linarith,
    Spread.bin_pos a j,Spread.bin_pos a k,jl,ju,kl,ku⟩

end
end CoulombR12.CycleBins
