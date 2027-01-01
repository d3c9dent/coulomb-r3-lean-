import CoulombR12.CycleGather.Tally

/-! Turn the cubic date estimate into an unconditional integral bound on the corresponding fibres. -/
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

def Favour (x : Point obs cal d M ε v η k b a₀) (ch : loose a₀ pair)
    (θ τ μ : ℝ) :=
  (∃ δ e, Cluster x ch δ ∧ Wide x pair e ∧ 3*μ+e ≤ δ) ∧ Settles x pair (shift θ μ) τ

lemma match_gap (nn : 1 ≤ (n:ℝ)) (np : 0 < (n:ℝ))
    (a : (n:ℝ)^(-h₁) ≤ 4*δ₁) (b : 3*μ+h₁ ≤ δ) :
    (n:ℝ)^(-δ) ≤ 6*(rebate n μ^3*δ₁) := by
  have d : 0 < δ₁ := by linarith [Real.rpow_pos_of_pos np (-h₁)]
  calc
    _ ≤ (n:ℝ)^(-μ*↑(3:ℕ)+ -h₁) := Real.rpow_le_rpow_of_exponent_le nn
      (by norm_num;linarith)
    _ = rebate n μ^3 * (n:ℝ)^(-h₁) := by rw [Real.rpow_add np,Real.rpow_mul_natCast,rebate]; exact np.le
    _ ≤ rebate n μ^3 * (4*δ₁) := mul_le_mul_of_nonneg_left a
      (pow_nonneg (Real.rpow_pos_of_pos np _).le _)
    _ ≤ _ := by
      have p : 0 < rebate n μ^3*δ₁ := mul_pos (pow_pos (Real.rpow_pos_of_pos np _) _) d
      linarith

include pay info caps full ep ch g in
lemma due (h : Favour x₁ ch θ τ μ) :
    let f := tally F ch D₀ v η (shift θ μ) τ Q₁ (rebate n μ) k x₁.record
    x₁.cost * normAt x₁ pair (date x₁ pair) ≤ power n τ * f (date x₁ pair) ∨
      x₁.cost ≤ power n τ * ∫⁻ t, f t := by
  by_cases e : normAt x₁ pair (date x₁ pair) = 0
  · left; rw [e,mul_zero]; exact bot_le
  obtain ⟨⟨δ,l,q,u,a⟩,c⟩ := h
  obtain ⟨χ,_,r⟩ := c e
  have s := CycleActual.shot info x₁ ch r.ok.time.2 g.setup.sample e
  obtain ⟨i,m⟩ := CycleBins.locate pay info x₁ ch r.ok s
    (tol_pos g.setup.sample.one χ τ).le
    (CycleBins.le_one r.small g.data.positive g.setup.sample.one) r.lo g.top
  have r₁ := match_gap g.setup.sample.one g.setup.sample.pn (le_trans u m.high) a
  have j := CycleBins.hit pay info caps full ep x₁ g ch r s m
  dsimp only at j
  rw [←line_at x₁ ch q r₁] at j
  have p : 1 ≤ power n τ := (FirstEquality.power_zero (n:=n)).symm.le.trans
    (power_le g.setup.sample.one g.data.positive.le)
  rcases j with j|j
  · exact .inl (j.trans ((part ch i _ _).trans (le_mul_of_one_le_left bot_le p)))
  exact .inr (j.trans ((lintegral_mono (part ch i _)).trans (le_mul_of_one_le_left bot_le p)))

include pay info caps full ep z g ch card in
lemma pay_pair (sm : 2*τ ≤ μ) :
    Cover θ (power n (-2*τ)) (fun x : Point obs cal d M ε v η k b a₀ =>
      Favour x ch θ τ μ) := by
  exact CycleBins.boost pay caps ep ch
    (tally F ch D₀ v η (shift θ μ) τ Q₁ (rebate n μ) k) (tally_m ch g)
    (fun _ => tally_cost z ch g card sm) (fun x h => due pay info caps full ep x ch g h)

include pay info caps full ep z g in
theorem covered (sm : 2*τ ≤ μ) :
    Cover θ 1 (fun x : Point obs cal d M ε v η k b a₀ =>
      ∃ pair, ∃ ch : loose a₀ pair, Favour x ch θ τ μ) := by
  refine CycleChance.Cover.family (K₁:=power n (-2*τ))
    (fun pair x => ∃ ch : loose a₀ pair, Favour x ch θ τ μ) ?_ ?_ (fun _ p => p)
  · rintro pair x ⟨ch,h⟩
    obtain ⟨_,_,b,_,_⟩ := h.1
    exact (pay_pair (θ:=θ) pay info caps full ep z ch g b.1 sm).imp
      (fun _ a => by obtain ⟨_,t⟩ := a; exact t) le_rfl
  intro x _
  have s : (Fintype.card (a₀.J.verts × a₀.J.verts):ℝ≥0∞) ≤ power n τ := by
    apply le_trans _ g.pairs
    rw [Fintype.card_prod,Nat.cast_mul,pow_two]
    exact mul_le_mul' (by exact_mod_cast CycleSeat.size z) (by exact_mod_cast CycleSeat.size z)
  have pp := g.data.positive
  refine (mul_le_mul' s le_rfl).trans ?_
  rw [←power_plus g.setup.sample.pn,← FirstEquality.power_zero (n:=n)]
  exact power_le g.setup.sample.one (by linarith)

end
end CoulombR12.CycleGather
