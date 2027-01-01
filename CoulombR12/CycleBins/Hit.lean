import CoulombR12.CycleBins.Line

/-! At a given span the two true-scale alternatives yield either pointwise or integrated domination. -/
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

variable (g : Funds F S w A τ R Q₁ ξ v η k n D₀)
    (ch : loose a₀ pair) {i₃ : Grid n}

lemma le_one (h : χ ≤ 1-3*τ) (tp : 0 < τ) (hn : 1 ≤ (n:ℝ)) : tol n χ τ ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith only [h,tp])

lemma held (r : Rate x₁ pair p χ θ τ) (d₀ : 0 < δ) (d₁ : δ ≤ 1)
    (h : pos x₁ pair (p (side a₀ pair)) < tol n χ τ) :
    x₁.cost * ENNReal.ofReal (Jfac F w (degree w k η) *
        (δ*tol n χ τ*(vel x₁ pair (p (side a₀ pair))+tol n χ τ))^2) ≤
      ENNReal.ofReal δ * allowance a₀ v θ τ := by
  have t := r.held h
  refine le_trans ?_ (mul_le_mul' (le_refl (ENNReal.ofReal δ)) t)
  rw [mul_left_comm (ENNReal.ofReal δ),←ENNReal.ofReal_mul d₀.le]
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
  unfold heldFee
  rw [show ∀ A B C : ℝ, A*(δ*B*C)^2 = δ^2*(A*(B*C)^2) from by intros;ring]
  exact mul_le_mul_of_nonneg_right (by nlinarith : δ^2 ≤ δ)
    (mul_nonneg (jp ..).le (sq_nonneg _))

include pay info caps full ep g ch in
lemma hit (r : Rate x₁ pair p χ θ τ) (h : Shot x₁ pair (p (side a₀ pair)))
    (m : Localized x₁ pair p (gap i₃) (tol n χ τ) (xbin i₃) (vbin i₃)) :
    let f := line F ch D₀ v η θ τ Q₁ k i₃ x₁.record
    x₁.cost * normAt x₁ pair (p (side a₀ pair)) ≤ f (p (side a₀ pair)) ∨
      x₁.cost ≤ ∫⁻ s, f s := by
  have a := CycleGuide.meet pay info caps full x₁ g.data ep r.mx r.light r.safe
    r.small ch r.ok h m (tiny x₁ r m)
  have o := fits x₁ m h (le_one r.small g.data.positive (CycleGuide.n1 (obs:=obs))) g.max
  let f := watch F ch D₀ 6 (gap i₃) (px F w (degree w k η) i₃)
    (qx F w (degree w k η) i₃) x₁.record
  simp only [line,ite_eq_left o]
  rcases le_or_gt (gap i₃ * tol n χ τ) (pos x₁ pair (p (side a₀ pair))) with l|l
  · left
    have t := obs.first x₁.z.x
    have wt : 0 < x₁.wt (side a₀ pair) :=
      t.setup.toSetup.total_pos _ _ _ ⟨t.pos.le,le_rfl⟩
    have b := a.big (m.p₁.trans (max_eq_left l).le)
      (zero_lt_one.trans_le g.setup.sample.one) wt (zero_le_one.trans g.setup.sample.paid) h.pays
    apply (mul_le_mul' le_rfl b).trans
    rw [←mul_assoc]
    exact mul_le_mul' (r.direct.trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (by linarith [m.high])) le_rfl)) le_rfl
  right
  have b := a.small (m.p₁.trans (max_eq_right l.le).le)
  have mf : Measurable f :=
    (CycleSeat.watch_m F ch (g.setup.data _ m.dp m.ds).m).comp (measurable_const.prodMk measurable_id)
  change x₁.cost ≤ ∫⁻ s, ENNReal.ofReal (gap i₃)*allowance a₀ v θ τ*f s
  rw [lintegral_const_mul _ mf]
  apply (mul_one x₁.cost).symm.le.trans
  apply (mul_le_mul' le_rfl b).trans
  rw [←mul_assoc]
  exact mul_le_mul' (held x₁ r m.dp m.ds
    (l.trans_le (mul_le_of_le_one_left a.rp m.ds))) le_rfl

end
end CoulombR12.CycleBins
