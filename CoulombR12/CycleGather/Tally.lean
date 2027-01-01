import CoulombR12.CycleGather.Line

/-! Absorb the finite grid and the date choices before letting the price exponent decrease. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleGather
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
open CycleLarge (cutoff Policy Rare limits scale debt_nn Sparse)
open CycleCoarse (Hot Cold)
variable (pol : Policy w θ v η τ) (price : Price F w A k η τ n)
    (sp : Sparse x₁) (cold : ¬Hot x₁.z)
variable {h : Anchor.Mount a₀}
    {u₃ : X}
open ChordSection (mask)
open CycleCoarse (internal_edge)
open Admission (witnesses extract origin Sources)
open IntervalVolume (Plain)
variable (frame : Info obs cal d M ε v η χ k (b+1) (lim w.g k η) (J₁ ∩ Initial.inner F S n))
open CycleSparse (High pool field stamp)
open RootMove (PinsAt)
open Interior (overhead)
open CycleCentre (admitted Allows)
variable {p₂ : PhasePoint} {y₄ : PinsAt a₀} {root : a₀.J.verts}
    {f₄ : Space a₀ → ℝ≥0∞}
open ChordFlight (Quiet Same idx_ne distinct self_pred)
open ChordData (signed)
open SelectedPins (pin)
open CycleBase (zone pins)
variable {u₂ u₄ : a₀.J.verts} {R₀ : Set RoughPin} {q₄ : RoughPin}
  (free : h.free u₂) (calm : Quiet h {u₂} u₄) (edge₀ : loose a₀ (u₂,u₄))
open CycleBranch (base atPin density gain law)
open CycleRotate (turn init)
variable (rim : root ∈ CycleTrim.path (chart a₀) pair.1 pair.2)
    (away : (chart a₀).edge (h.idx u₂) ∉ ringOf a₀.twigs s(pair.1,pair.2))
    (setup : CycleSeat.Setup F w A G₀ R Q₁ ξ v D₀ n)
open ChordFlight (depth)
open CycleNested (locus)
open CycleBranch (premium)
open CycleRelocate (Settles cut)
variable {other : a₀.J.verts × a₀.J.verts} {i₇ : internal a₀}
    (g : Funds F S w A τ R Q₁ ξ v η k n D₀)
    (ovh : overhead A v ≤ Initial.ud/2)
open CycleExtra (Extra Outside Wide On width₀ width₁ rimAt)
open CycleChoice (Cluster)
open CycleBins (Ok gap px qx xbin vbin)
open CycleIntegral (count)
variable {i₃ : Grid n} {ζ μ : ℝ} (zp : 0 < ζ) (zs : ζ ≤ 1)
    (card : 4 ≤ Fintype.card (ring ch).rim)

def shift (θ μ : ℝ) := θ-μ/20
def rebate (n : ℕ) (μ : ℝ) := (n:ℝ)^(-μ)

include g z ch in
lemma saving (sm : 2*τ ≤ μ) :
    Seeds.target (shift θ μ) v a₀ * ENNReal.ofReal (count (ring ch).rim^2*rebate n μ) ≤
    Seeds.target θ v a₀ := by
  have sz : Fintype.card (ring ch).rim ≤ degree w k η :=
    (Fintype.card_le_of_injective _ (Subtype.val_injective (p:=fun i => i ∈ (ring ch).rim))).trans
      (CycleSeat.size z)
  have nn := g.setup.sample.one
  have np := g.setup.sample.pn
  have b : ENNReal.ofReal (count (ring ch).rim^2*rebate n μ) ≤ power n τ * power n (-μ) := by
    rw [CycleIntegral.count,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast]
    exact mul_le_mul' ((pow_le_pow_left' (by exact_mod_cast sz :
      (Fintype.card (ring ch).rim:ℝ≥0∞) ≤ (degree w k η:ℝ≥0∞)) 2).trans g.pairs) le_rfl
  refine (mul_le_mul' le_rfl b).trans ?_
  rw [Seeds.target,Seeds.target,←power_plus np,←power_plus np]
  apply power_le nn
  unfold shift
  linarith

def tally (F : FlowData a σ) (ch : loose a₀ pair) (D₀ : Set PhasePoint)
    (v η θ τ Q₁ ζ : ℝ) (k : ℕ) (y : Space a₀) (s : ℝ) :=
  ∑ i : Grid n, line F ch D₀ v η θ τ Q₁ ζ k i y s

include g ch in
lemma tally_m :
    Measurable (uncurry (tally F ch D₀ v η θ τ Q₁ ζ k)) :=
  Finset.measurable_sum _ (fun i _ => line_m ch g i)

include g ch z card in
theorem tally_cost (sm : 2*τ ≤ μ) :
    (∫⁻ y, ∫⁻ s, tally F ch D₀ v η (shift θ μ) τ Q₁ (rebate n μ) k y s ∂volume
      ∂innerLaw (laws w cal A v L a₀.F) (internal a₀)) ≤
      power n (-3*τ) * Seeds.target θ v a₀ := by
  have m (i : Grid n) (y) :
      Measurable (line F ch D₀ v η (shift θ μ) τ Q₁ (rebate n μ) k i y) :=
    (line_m ch g i).comp (measurable_const.prodMk measurable_id)
  have l (i : Grid n) : Measurable fun y =>
      ∫⁻ s, line F ch D₀ v η (shift θ μ) τ Q₁ (rebate n μ) k i y s :=
    (line_m ch g i).lintegral_prod_right'
  have np := g.setup.sample.pn
  have p : 0 < rebate n μ := Real.rpow_pos_of_pos np _
  have s : rebate n μ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos g.setup.sample.one
    (by linarith [g.data.positive])
  unfold tally
  simp_rw [lintegral_finsetSum _ (fun i _ => m i _)]
  rw [lintegral_finsetSum _ (fun i _ => l i)]
  refine (Finset.sum_le_sum (fun i _ => line_cost z ch g p s card i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine (mul_le_mul' g.bins (mul_le_mul' (mul_le_mul' le_rfl g.bill) le_rfl)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (saving (θ:=θ) z ch g sm))
  rw [allowance,show -3*τ = τ+-6*τ+2*τ by ring,power_plus np,power_plus np]
  ring

lemma part (i : Grid n) (y : Space a₀) :
    line F ch D₀ v η θ τ Q₁ ζ k i y ≤ tally F ch D₀ v η θ τ Q₁ ζ k y :=
  fun s => Finset.single_le_sum (f:=fun i => line F ch D₀ v η θ τ Q₁ ζ k i y s)
    (fun _ _ => bot_le) (Finset.mem_univ i)

end
end CoulombR12.CycleGather
