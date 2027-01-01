import CoulombR12.PairFlight.Height

/-! Extract actual visits on the closed prefix, including the possible endpoint jump. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairFlight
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
open Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}
open VelocityTest (name)
open Passages.Individual (Isolated)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)

open ChordData (sharp)
open FineGate (delay)
open CoulombR12.Tree (μ₁)

lemma lag (F : FlowData a σ) :
    ∀ᶠ n : ℕ in atTop, 2 * FineGate.delay n ≤ cell σ F.base.L0 := by
  have p : 0 < cell σ F.base.L0 := (cell_spec F.base.hT F.base.hL0).1
  filter_upwards [Fan.shrink (half_pos p) (by norm_num : -(0.36:ℝ) < 0)] with n h
  unfold FineGate.delay; linarith only [h]

lemma visits (h : Graph.Setup P) (sz : P.N = n)
    (v : P.N^(-(0.0004:ℝ)) ≤ e.initialScale * Marks.again e s P.t₁)
    (p : 2 * FineGate.delay n ≤ s) : ReturnsTo P e.left e.right := by
  have tr := Marks.trace h.h0 e
  have q : 0 < Marks.again e s P.t₁ := pos_of_mul_pos_right
    ((Real.rpow_pos_of_pos P.hN _).trans_le v) tr.speed.le
  obtain ⟨t,a,u,b,l,w⟩ := tr.attained q
  have both (r) (y : r ∈ Icc 0 P.t₁)
      (g : Marks.again e s P.t₁ ≤ height P.N e.initialScale (Repeat.radius e) r) :
      P.r e.left e.right r ≤ sharp n := by
    rw [←sz]
    exact radius (by linarith [h.n₃] : 1 ≤ P.N) tr.speed (tr.pos r y)
      (v.trans (mul_le_mul_of_nonneg_left g tr.speed.le))
  intro r
  by_cases m : FineGate.delay n ≤ |t-r|
  · exact ⟨t,a,m,both t a (w.symm.trans_le (min_le_left ..))⟩
  refine ⟨u,b,?_,both u b (w.symm.trans_le (min_le_right ..))⟩
  linarith [abs_sub_le t r u,abs_sub_comm r u]

lemma flip (v : ReturnsTo P i l) : ReturnsTo P l i := by
  intro s
  obtain ⟨t,m,g,a⟩ := v s
  exact ⟨t,m,g,by rwa [P.r_symm]⟩

lemma from_alarm (reg : Dates.Ready cal A w.p Λ d M P)
    (lg : PairStage.Log cal A n γ) (small : γ ≤ A.ψ/40) (sm : A.ψ/20 ≤ μ₁)
    (light : Marks.weight e σ A.Tbar A.A ≤ (n:ℝ)^μ₁)
    (p : 2 * FineGate.delay n ≤ cell σ F.base.L0)
    (u : PairStage.Alarm F A Λ e) (ordinary : ¬Marks.marked F.base A.ψ e) :
    ReturnsTo P e.left e.right := by
  obtain ⟨_,i,o⟩ := u.resolve_left fun v => ordinary v.1
  exact visits reg.setup reg.size (both reg lg small sm i o light) p

end
end CoulombR12.PairFlight
