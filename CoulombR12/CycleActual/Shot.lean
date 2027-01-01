import CoulombR12.CycleActual.Dates

/-! True scales at the omitted time, either orientation, and exact physical normalized density. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleActual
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

def sizeAt (x₁ : Point obs cal d M ε v η k b a₀) (y : a₀.J.verts × a₀.J.verts) (s : ℝ) :=
  let e := leg x₁ (side a₀ y)
  phaseDiff x₁.paths e.left e.right (pin s)

def pos (x₁ : Point obs cal d M ε v η k b a₀) (y : a₀.J.verts × a₀.J.verts) (s : ℝ) :=
  ‖(sizeAt x₁ y s).1‖
def vel (x₁ : Point obs cal d M ε v η k b a₀) (y : a₀.J.verts × a₀.J.verts) (s : ℝ) :=
  TreeVolume.scale n (sizeAt x₁ y s)
def normAt (x₁ : Point obs cal d M ε v η k b a₀) (y : a₀.J.verts × a₀.J.verts) (s : ℝ) :=
  normal x₁.z (side a₀ y) s
def mark (x₁ : Point obs cal d M ε v η k b a₀) (y : a₀.J.verts × a₀.J.verts) (s : ℝ) :=
  rate n a (blockLen σ n) A.A x₁.paths.t₁ (s,sizeAt x₁ y s)

lemma direct (ch : loose a₀ pair) :
    let e := leg x₁ (side a₀ pair)
    s(e.left,e.right) = s(code a₀ pair.1,code a₀ pair.2) :=
  labels_spec obs.hn (obs.hc x₁.z.x) (side a₀ pair) (by
    rw [Sym2.mk_isDiag_iff]; exact ch.ne)

lemma orient (ch : loose a₀ pair) :
    wave x₁.paths a₀ pair s = castPin s (sizeAt x₁ pair s) ∨
    wave x₁.paths a₀ pair s = -castPin s (sizeAt x₁ pair s) := by
  have a := direct x₁ ch
  dsimp only at a
  simp only [wave,actual,sizeAt,phaseDiff,TreeVolume.Kick.cast_sub]
  rcases Sym2.eq_iff.mp a with ⟨h,l⟩ | ⟨h,l⟩
  · left; rw [h,l]
  right; rw [h,l,neg_sub]

include info in
lemma density (_ch : loose a₀ pair) (ts : s ≤ x₁.paths.t₁) :
    normAt x₁ pair s = ENNReal.ofReal ((x₁.wt (side a₀ pair))⁻¹ * (n:ℝ)⁻¹) * mark x₁ pair s := by
  have h := obs.first x₁.z.x
  have wt : 0 < x₁.wt (side a₀ pair) :=
    h.setup.toSetup.total_pos _ _ _ ⟨h.pos.le,le_rfl⟩
  have d := ts
  have ht := h.first.mem.2.trans F.hT
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr wt.le),ENNReal.ofReal_inv_of_pos wt,mul_assoc]
  unfold normAt normal Volume.density samplePin
  simp only [motion_true h.orbit.physical ht _ d]
  unfold mark
  rw [show A.Tbar = a from info.len.symm]
  rfl

include info in
lemma phase (pair : a₀.J.verts × a₀.J.verts) (ts : s ≤ x₁.paths.t₁) : sizeAt x₁ pair s ∈ FreePin.phase n (infR F.base w.β) (radius F w) := by
  let e := leg x₁ (side a₀ pair)
  have r := (info.motions x₁.z.x).bd e.left e.right e.property.2.2 (pin s)
    ⟨le_max_right ..,max_le ts (obs.first x₁.z.x).pos.le⟩
  have l := r.phase
  rw [(obs.first x₁.z.x).setup.size] at l
  exact l

end
end CoulombR12.CycleActual
