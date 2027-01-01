import CoulombR12.WindowPayment.Pin

/-! Subcase 2a on the actual unmarked product over the internal tree. A sharper bound without the fifteen first-level exponents suffices. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WindowPayment
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates Sync
open Passages Passages.Angles Reduction
open TreeVolume (Ed label)
open FirstEquality (power power_plus power_le)
open Seeds (Compatible internal graphOf)
open VelocityTest (name keptSet)
open Flight (adjusted)
open IntervalEvent (Hit Duo)
open IntervalTail (Costs span)
open IntervalDetails (charge)
open IntervalDecision (Heavy)
open CoulombR12.Tree (μ₁)
open CoulombR3.Section4.Marginal (Free)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {n k : ℕ} {a σ D Z d M C ε N β χ ρ δ τ v Q G q R : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {H : Full n} {Λ : Finset ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {F : FlowData a σ}
    {cal : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {η : ℝ} {I₀ : Full n} {a₀ : Specification.Route w H}
    {l : Ed a₀.q} {s₁ s₂ : ℝ} {e f : LocalEdge P} {p : LocalTestParams}
    (tr : Monitor.Stopped F w A D Z Λ z₀ hn hc x₀)
    (reg : Dates.Ready cal A w.p Λ d M P)
    (hit : Hit F A p s₁ s₂ e) (cost : Costs cal A p P.N)
    (left : label a₀.q l = name e) (ml : l ∈ internal a₀)
    (off : ¬Marks.marked F.base A.ψ e)
    (plain : ¬Marks.marked F.base A.ψ f)
    (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (pair : Duo F w A β η k hn hc e f I₀ (graphOf a₀))
    (co : Compatible w F.base A β k hn hc a₀)

open TreeVolume (Config)
open Volume (paired tagged laws)
open OneChord (spine onTree)
open Excisions (slow)
variable {K J : ℝ≥0∞}

lemma control {μ : Measure RoughPin} (h : TreeVolume.Control a σ R C D μ)
    (rp : 0 < R) : Excisions.Density μ (ENNReal.ofReal D) R := by
  obtain ⟨m,p,f⟩ := h.dom
  have := Fork.velocity_finite rp
  refine ⟨m,p,f.trans ?_⟩
  have b : FreePin.ref a σ R m ≤ volume.prod (m.prod (roughPinVelocityLaw R)) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  intro E
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_right (b E) _

lemma laws_control (fees : Volume.OrdinaryFees w B A n) (lo : 0 ≤ v) (hi : v ≤ 1/18)
    (free : ∀ i ∈ internal a₀, ¬tagged a₀.F a₀.q i ∧ ¬paired a₀.q i)
    (cal : Calibration B) (L : Volume.Shell a₀.q) (i : spine a₀) :
    TreeVolume.Control A.Tbar B.T (Volume.extent w B) (Volume.ceiling w B A)
      (Volume.constant w B A * Real.log n ^ 3) (onTree a₀ (laws w cal A v L a₀.F) i) := by
  obtain ⟨no,f⟩ := free _ (ChordFlight.mem i)
  unfold OneChord.onTree
  rw [Volume.price_eq _ _ _ _ _ _ _ f,ite_eq_right no,one_smul]
  exact fees.control _ lo hi _

def origin (I : Type) [Fintype I] (w : Coordinates.Range) (B : VlasovBackground)
    (A : Graph.Settings) (n : ℕ) (C : ℝ) (J : ℝ≥0∞) :=
  ordinary I A.Tbar B.T (Volume.extent w B) C
    (ENNReal.ofReal (Volume.constant w B A * Real.log n ^ 3))
    (ENNReal.ofReal (Volume.ceiling w B A)) J

def quickFee (w : Coordinates.Range) (p : LocalTestParams) :=
  10*p.chi + p.lamStar + TwoWeights.loss w - min Fan.α₀ μ₁

def quickPower (w : Coordinates.Range) (p : LocalTestParams) :=
  -1+14*p.chi + p.lamStar + TwoWeights.loss w + 15*w.p.nu - min Fan.α₀ μ₁

theorem ordinary_payment (nn : 1 ≤ (n:ℝ)) (p : LocalTestParams)
    (fees : Volume.OrdinaryFees w B A n) (lo : 0 ≤ v) (hi : v ≤ 1/18)
    (free : ∀ i ∈ internal a₀, ¬tagged a₀.F a₀.q i ∧ ¬paired a₀.q i)
    (cal : Calibration B) (L : Volume.Shell a₀.q) (i : spine a₀)
    (cp : 0 < C) (qp : 0 < Q)
    {E : Set (Config (spine a₀) × PhasePoint)} {S : Set PhasePoint} (ms : MeasurableSet S)
    (h : ∀ t z, (t,z) ∈ E → t.1 i ∈ slow A.Tbar B.T (C*Q) ∧ t.2 ∈ S) :
    Paid A p n Q (quickFee w p) (onTree a₀ (laws w cal A v L a₀.F)) E
      (origin (spine a₀) w B A n C (volume S) * ENNReal.ofReal 4 * logCost n A *
        power n (quickPower w p)) := by
  have u := laws_control fees lo hi free cal L
  have fin : ∀ j, IsFiniteMeasure (onTree a₀ (laws w cal A v L a₀.F) j) := fun j => (u j).fin
  have d₀ := Volume.extent_pos w B
  have b := pin (n:=n) i (control (u i) d₀) (fun j => (u j).mass) d₀ cp qp A.Tbar B.T ms h
  refine (scale A p (quickFee w p) (zero_lt_one.trans_le nn) qp b).mono ?_
  refine mul_le_mul_right (power_le nn ?_) _
  unfold quickFee quickPower
  linarith only [w.p.hnu_pos]

end
end CoulombR12.WindowPayment
