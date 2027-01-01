import CoulombR12.CyclePeak.Low

/-! Local calibration supplies the two true-scale inequalities at all positive and clamped times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CyclePeak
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
open CycleInvoice (Price alpha beta tax)
open VelocityTest (keptSet imageEdge upEdge downEdge)
open Reduction Coordinates.Replay
open Reduction.Blocks (embed_inj)
open FirstEquality (part mem_retained)
variable {f₁ f₂ i₆ j₂ : Sym2 (Fin n)} {M₁ M₂ B₁ : ℝ}
variable (rk : graphNullity (graphOf a₀).coe ≤ 1)
open Spread (onEdges_eq inner_loop retained_of_ne)
open Coordinates.Range (Given)
open CycleTree (At eq_at le_at at_le top runner debt available eligible expo big)
open VelocityTest (Two)
open CycleActual (leg)
open Passages.Individual (Isolated)
open CycleLarge (cutoff Policy Rare limits scale debt_nn)
open CycleRetiming (changed Far)
open CycleInvoice (Slow)
variable {Q₀ x₂ y₃ : ℝ}

variable (pol : Policy w θ v η τ) (price : Price F w A k η τ n)
    (sm : Small cal A d τ n) (rare : Rare x₁ pair)

def height (x : Point obs cal d M ε v η k b a₀) (y : a₀.J.verts × a₀.J.verts) :=
  At x (side a₀ y)

structure Peak (x : Point obs cal d M ε v η k b a₀)
    (y : a₀.J.verts × a₀.J.verts) (τ : ℝ) : Prop where
  bound : height x y ≤ 1/3
  position : ∀ t ≤ x.paths.t₁, tol n (height x y) τ ≤ pos x y t
  speed : ∀ t ≤ x.paths.t₁, vel x y t ≤ (n:ℝ)^(-height x y)

lemma actual_speed (pair : a₀.J.verts × a₀.J.verts) (s : ℝ) :
    vel x₁ pair s = x₁.paths.qScale (leg x₁ (side a₀ pair)).left
      (leg x₁ (side a₀ pair)).right (pin s) := by
  unfold CycleActual.vel
  have q : x₁.paths.N = n := (obs.first x₁.z.x).setup.size
  rw [show x₁.paths.qScale (leg x₁ (side a₀ pair)).left (leg x₁ (side a₀ pair)).right (pin s) =
    TreeVolume.scale x₁.paths.N (CycleActual.sizeAt x₁ pair s) from rfl,q]

include pay caps ep sm rare in
theorem peak (tp : 0 < τ) : Peak x₁ pair τ := by
  let e := leg x₁ (side a₀ pair)
  have r := (pay.survey.post x₁.z.x).1
  have i := rare.2.2.2.1
  have app := r.cert e i.1
  obtain ⟨G,q,_,_,g,_⟩ := r.cert e i.1
  have np : 0 < (n:ℝ) := CycleAlign.pp (obs:=obs)
  have a : (1:ℝ) ≤ n := le_of_lt (big obs.hn)
  have h : G.Dscale ≤ (n:ℝ)^(-(5*τ)) := by
    have l : primary e < x₁.paths.N^(-A.ψ/100) := i.2.1
    rw [G.peak_eq,q]
    have sz : x₁.paths.N = n := r.size
    rw [sz] at l
    exact l.le.trans (Real.rpow_le_rpow_of_exponent_le a (by linarith only [sm.low]))
  have m : (n:ℝ)^height x₁ pair ≤ (n:ℝ)^τ*G.Wscale := by
    rw [height,eq_at,CycleRetiming.weight caps ep x₁ rare.1]
    have b : Dates.mass F.base A e ≤ Dates.cost cal A * Real.log (obs.paths x₁.z.x).N * G.Wscale :=
      by rw [Profile.Wscale,q]; exact Dates.mass_upper A r.setup.n₃ app
    rw [r.size] at b
    exact b.trans (mul_le_mul_of_nonneg_right sm.log G.Wscale_pos.le)
  have u : (n:ℝ)^height x₁ pair * G.Q ≤ (n:ℝ)^(-(4*τ)) := by
    refine (mul_le_mul_of_nonneg_right m G.hQ.le).trans ?_
    rw [mul_assoc,mul_comm G.Wscale,←G.Dscale_eq]
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ)^τ)).trans_eq
      (by rw [←Real.rpow_add np];congr 1;ring)
  have low := h
  unfold Profile.Dscale at low
  rw [r.size] at low
  have l := lower obs.hn tp G.p_pos G.hQ low u
  have b := r.floor e
  rw [r.size,←q] at b
  obtain ⟨y₀,z₀⟩ := speeds obs.hn tp b u
  have time (s : ℝ) (ts : s ≤ x₁.paths.t₁) : pin s ∈ Icc 0 x₁.paths.t₁ :=
    ⟨le_max_right ..,max_le ts r.date.le⟩
  refine ⟨y₀,fun t h => l.trans (G.minimum _ (time t h)),?_⟩
  intro t k
  rw [actual_speed]
  exact (G.hq _ (time t k)).2.trans ((mul_le_mul_of_nonneg_right
    (g.le.trans sm.const) G.hQ.le).trans z₀)

end
end CoulombR12.CyclePeak
