import CoulombR12.CycleGather.Point

/-! Use the date saving to discharge the low and the single-heavy price conditions. -/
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

def payback (χ : ℝ) := 100*χ

lemma scales : μ₁ ≤ μ₀ ∧ 2*μ₀+3*payback μ₀ ≤ width₀ ∧
    2*μ₁+3*payback μ₁ ≤ width₁ ∧ payback μ₀ < 1/10 := by
  norm_num [payback,width₀,width₁,Initial.ud,μ₀,μ₁,Tree.d₀,Fan.η]

include pol in
lemma ledger (a₀ : Specification.Route w H) (m : μ₁ ≤ μ) :
    2*μ+4*w.α+tax a₀ v (shift θ (payback μ))+9*τ+payback μ/4+debt w ≤ 0 := by
  have h : tax a₀ v (shift θ (payback μ)) = tax a₀ v θ-payback μ/2 := by
    unfold shift tax
    ring
  rw [h]
  unfold payback
  have u := CycleLarge.budget (a₀:=a₀) pol
  have t := (limits pol).2.2.2.2
  linarith only [u,t,pol.tp,pol.ep,pol.vp,m,scale.1,scale.2.1]

include pay info pol ch price in
theorem settle (wd : Wide x₁ pair (2*μ)) (l : μ₁ ≤ μ) (p : μ ≤ μ₀)
    (ld : Light x₁ χ) (mx : η ≤ χ) (sm : χ ≤ 1-3*τ)
    (room : 3*v+2*μ ≤ χ/2)
    (charge : x₁.cost ≤ power n (-(χ-payback μ/4-debt w))) :
    Settles x₁ pair (shift θ (payback μ)) τ := by
  intro nz
  have t := CycleActual.original pay info x₁ ch
  have hit := CycleActual.shot info x₁ ch t.time.2 price.sample nz
  have mp : 0 < μ := CycleSparse.scales.1.trans_le l
  have a : 6*v ≤ χ := by linarith
  have r := CycleScalar.bridge price.nn price.fixed room wd
  have b : (n:ℝ)^(-(2*μ+4*w.α)) ≤ spread a₀ x₁.p pair*x₁.wt (side a₀ pair) := by
    rw [neg_add,Real.rpow_add price.sample.pn]
    exact mul_le_mul wd (x₁.z.st.lower pol.ep _ (CycleSeat.mem ch))
      (by positivity) (Spread.width_nn ..)
  have c := ledger pol a₀ l
  have up := (limits pol).2.2.2.2
  have small : 2*μ₀+4*CycleLarge.cutoff ≤ 1 := by
    norm_num [CycleLarge.cutoff,μ₁,μ₀,Tree.d₀,Fan.η]
  have cp : 0 ≤ χ := pol.ep.le.trans mx
  have tp := pol.tp
  refine ⟨χ,a,CycleInvoice.settle x₁ ch price charge hit mx sm ld (.inr a) t
    (fun _ _ _ => r) cp (by linarith) b (by linarith) (by linarith) ?_⟩
  exact fun _ => ⟨0,CycleInvoice.normal x₁ price hit sm,by linarith [w.ha]⟩

include pay info caps pol ch price in
lemma low (a : Light x₁ μ₀) (b : Wide x₁ pair (2*μ₀)) (c : Cluster x₁ ch width₀) :
    Favour x₁ ch θ τ (payback μ₀) := by
  refine ⟨⟨_,_,c,b,by linarith only [scales.2.1]⟩,?_⟩
  obtain ⟨_,hp,tp,vp,_⟩ := limits pol
  have l : μ₀ ≤ payback μ₀/4 ∧ 4*CycleLarge.cutoff < μ₀ ∧
      payback μ₀/4+3*CycleLarge.cutoff < 1 ∧ 3*CycleLarge.cutoff+2*μ₀ ≤ payback μ₀/4/2 := by
    norm_num [payback,CycleLarge.cutoff,μ₀,μ₁,Tree.d₀,Fan.η]
  refine settle pay info x₁ ch pol price b scales.1 le_rfl (χ:=payback μ₀/4)
    (fun i m => (a i m).trans (Real.rpow_le_rpow_of_exponent_le price.nn l.1))
    (by linarith [pol.ep]) (by linarith) (by linarith) ?_
  rw [sub_self,zero_sub,neg_neg]
  exact CycleTree.base caps pol.ep x₁ (CycleTree.budget caps pol.ep x₁)

include pay info pol ch price in
lemma high (a : CycleSparse.High x₁ f₁) (b : Wide x₁ pair (2*μ₁)) (c : Cluster x₁ ch width₁) :
    Favour x₁ ch θ τ (payback μ₁) := by
  refine ⟨⟨_,_,c,b,by linarith only [scales.2.2.1]⟩,?_⟩
  obtain ⟨_,hp,tp,vp,_⟩ := limits pol
  have l : 4*CycleLarge.cutoff < μ₀ ∧
      3*CycleLarge.cutoff+2*μ₁ ≤ μ₀/2 ∧ 4*CycleLarge.cutoff < 100*μ₁ := by
    norm_num [CycleLarge.cutoff,μ₀,μ₁,Tree.d₀,Fan.η]
  refine settle pay info x₁ ch pol price b le_rfl scales.1 a.light
    (by linarith [a.big,pol.ep]) (by linarith [a.cap,CycleLarge.small pol,pol.vp,pol.ep,
      pol.tp,CycleLarge.scale.1,w.ha]) (by linarith [a.big]) (a.charge.trans (power_le price.nn ?_))
  unfold payback
  linarith [CycleSparse.scales.1]

end
end CoulombR12.CycleGather
