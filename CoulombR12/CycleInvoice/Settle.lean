import CoulombR12.CycleInvoice.Real

/-! A usable rate at a genuine or replacement time, including both branches of the comparison test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleInvoice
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
open CycleBins (Rate Good Change Takes)
open CycleActual (leg)
open Spread (exceeds ringOf self_mem ring_mk)
variable (ch : loose a₀ pair) {Y₀' : Set ℝ}
open Spread (Mild Layout)
open CycleBins (Grid Funds degree radiusMax)
open Returns (Buffered Subpower)
open Comparison (region)
open TreeVolume (markFee markFee_pos boundsR)
open CycleSeat (factor radius)
variable {α : ℝ}
open CycleBins (Jfac allowance openFee heldFee)
open CycleRetiming (positive)
open CycleFunds (Accepted)
open TreeVolume (OnPath)
variable {B₀ : ℝ} {p₃ : Pins.Times n} {i₅ r₁ h₁ e₁ : ℝ}

variable (price : Price F w A k η τ n)
    (charge : x₁.cost ≤ power n (-r₁))
    (hit : Shot x₁ pair (p (side a₀ pair)))

def Slow (x : Point obs cal d M ε v η k b a₀)
    (pair : a₀.J.verts × a₀.J.verts) (p : Pins.Times n) (χ τ e : ℝ) :=
  vel x pair (p (side a₀ pair)) + tol n χ τ ≤ (tall (radius F w)+1)*(n:ℝ)^(-e)

lemma lower {N D b i : ℝ} (big : 3 ≤ N) (dp : 0 ≤ D) (h : N^(-i) ≤ D*b)
    (l : b ≤ N^χ) (mx : i+χ ≤ 2) :
    2*N^(-3:ℝ) ≤ D := by
  have p : 0 < N := by linarith
  have n : 1 ≤ N := by linarith
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos p χ)
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left l dp))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show 2 ≤ N by linarith) (Real.rpow_nonneg p.le (-3))) (Real.rpow_nonneg p.le χ)).trans ?_
  rw [mul_comm N,←Real.rpow_add_one p.ne',←Real.rpow_add p]
  exact Real.rpow_le_rpow_of_exponent_le n (by linarith)

include price hit in
lemma normal (sm : χ ≤ 1-3*τ) : Slow x₁ pair p χ τ 0 := by
  unfold Slow
  rw [neg_zero,Real.rpow_zero,mul_one]
  exact add_le_add hit.qh (CycleBins.le_one sm price.tp price.nn)

include price hit charge ch in
theorem settle (mx : η ≤ χ) (low : χ ≤ 1-3*τ)
    (light : Light x₁ χ) (sf : Safe a₀ v χ) (s : Slot x₁ pair p)
    (room : Room x₁ pair (spread a₀ p pair/4*tol n χ τ))
    (ip : 0 ≤ i₅) (m : χ/2-1/6 ≤ i₅)
    (gap : (n:ℝ)^(-h₁) ≤ spread a₀ p pair*x₁.wt (side a₀ pair))
    (sz : h₁+χ ≤ 2) (ok : h₁+i₅+tax a₀ v θ+8*τ ≤ r₁)
    (fixed : pos x₁ pair (p (side a₀ pair)) < tol n χ τ →
      ∃ e, Slow x₁ pair p χ τ e ∧ χ-2*e+tax a₀ v θ+9*τ ≤ r₁) :
    Rate x₁ pair p χ θ τ := by
  refine ⟨s,lower price.sample.big (Spread.width_nn ..) gap
    (light _ (CycleSeat.mem ch)) sz,mx,low,light,sf,room,
    direct x₁ price charge hit ip m gap ok,?_⟩
  intro h
  obtain ⟨e,u,t⟩ := fixed h
  exact persistent x₁ price charge hit u t

end
end CoulombR12.CycleInvoice
