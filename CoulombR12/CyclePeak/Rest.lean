import CoulombR12.CyclePeak.Peak

/-! Returns from the maximum over all edges except the prescribed deletion. -/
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

include rare in
lemma others : ∃ j, eligible a₀ j := by
  have d : ({side a₀ pair} : Finset _).card < x₁.z.E.card := by
    rw [Finset.card_singleton]
    exact lt_trans (by decide : 1 < 2) (loop_card x₁.z.st.cy)
  obtain ⟨g,m,z⟩ := Finset.exists_mem_notMem_of_card_lt_card d
  rw [Finset.mem_singleton] at z
  exact ⟨_,x₁.z.st.subset m,fun h => z (Option.some.inj (h.symm.trans rare.2.1))⟩

include rare in
lemma full_max (upper : ∀ j, eligible a₀ j → x₁.wt j ≤ (n:ℝ)^x₂) :
    Light x₁ (max x₂ (height x₁ pair)) := by
  intro f t
  have nn := (big obs.hn).le
  by_cases g : Spread.removed a₀ = some f
  · rw [Option.some.inj (g.symm.trans rare.2.1),←eq_at]
    exact Real.rpow_le_rpow_of_exponent_le nn (le_max_right ..)
  exact (upper f ⟨t,g⟩).trans (Real.rpow_le_rpow_of_exponent_le nn (le_max_left ..))

include rare rk caps ep in
lemma unique :
    ∃ x : ℝ, beta x₁ ≤ x ∧ Light x₁ (max x (height x₁ pair)) ∧
      x₁.cost ≤ power n (-(x+beta x₁)) := by
  obtain ⟨j,h,k⟩ := runner x₁ (others x₁ rare)
  have a := CycleTree.off x₁ rare.2.1
  have m := retained_of_ne rk (CycleSeat.mem rare.1) a h.1
    (fun e => h.2 (e.symm ▸ rare.2.1))
  obtain ⟨f,p,l,_⟩ := CycleTree.two x₁ rk j
  exact ⟨_,expo obs.hn (l.trans (k f (available x₁ p))),full_max x₁ rare k,
    CycleTree.one_price caps ep x₁ rk m (eq_at x₁ j).le⟩

include caps ep in
lemma income (h : eligible a₀ f₁) :
    x₁.cost ≤ power n (-(max (Scales.maximum w) (At x₁ f₁)-(debt w+Scales.maximum w))) := by
  have u := CycleTree.budget caps ep x₁
  have nn := (big obs.hn).le
  by_cases g : Scales.maximum w < At x₁ f₁
  · obtain ⟨f,m,l⟩ := CycleTree.prefer x₁ g h (eq_at x₁ f₁).le
    apply (CycleTree.single caps ep x₁ m l u).trans
    have z : 0 < Scales.maximum w := (Scales.bounds w 0 0).1.trans (Scales.bounds w 0 0).2.1
    rw [max_eq_right g.le]
    exact power_le nn (by linarith)
  rw [max_eq_left (le_of_not_gt g)]
  exact (CycleTree.base caps ep x₁ u).trans (power_le nn (by linarith))

include caps ep rare in
lemma general :
    ∃ x : ℝ, 0 ≤ x ∧ Light x₁ (max x (height x₁ pair)) ∧
      x₁.cost ≤ power n (-(x-(debt w+Scales.maximum w))) := by
  obtain ⟨j,h,k⟩ := runner x₁ (others x₁ rare)
  have z : 0 < Scales.maximum w := (Scales.bounds w 0 0).1.trans (Scales.bounds w 0 0).2.1
  exact ⟨_,z.le.trans (le_max_left ..),full_max x₁ rare (fun f p => (k f p).trans
    (Real.rpow_le_rpow_of_exponent_le (big obs.hn).le (le_max_right ..))),
    income caps ep x₁ h⟩

end
end CoulombR12.CyclePeak
