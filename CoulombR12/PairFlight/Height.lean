import CoulombR12.PairFlight.Measure

/-! Each of the three tests on a light unmarked edge forces two visits at small radius. -/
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

lemma radius {N Q r : ℝ} (nn : 1 ≤ N) (p : 0 < Q) (a : 0 < r)
    (h : N^(-(0.0004:ℝ)) ≤ Q * (N*r^2*Q)⁻¹) : r ≤ sharp N := by
  have y := zero_lt_one.trans_le nn
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)] at h
  have u : N^(-(0.0004:ℝ)) * N * r^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ p
    linarith only [h]
  apply le_of_sq_le_sq _ (Real.rpow_nonneg y.le _)
  apply le_of_mul_le_mul_left _ (show 0 < N^(-(0.0004:ℝ)) * N by positivity)
  refine u.trans (le_of_eq ?_)
  rw [←Real.rpow_mul_natCast y.le,←Real.rpow_add_one y.ne',←Real.rpow_add y]
  norm_num

lemma both (reg : Dates.Ready cal A w.p Λ d M P)
    (lg : PairStage.Log cal A n γ) (small : γ ≤ A.ψ/40) (sm : A.ψ/20 ≤ μ₁)
    (iso : Isolated F.base e A.ε) (occ : Marks.noMark e σ A.Tbar A.A A.ψ s P.t₁)
    (light : Marks.weight e σ A.Tbar A.A ≤ (n:ℝ)^μ₁) :
    P.N^(-(0.0004:ℝ)) ≤ e.initialScale * Marks.again e s P.t₁ := by
  have tr := Marks.trace reg.setup.h0 e
  have p : 0 < primary e := tr.hpos tr.first_mem
  have q := PairStage.conversion reg lg iso
  rw [←reg.size] at light
  have l := q.trans (mul_le_mul_of_nonneg_left light
    (mul_nonneg (Real.rpow_nonneg P.hN.le _) tr.speed.le))
  have o : 0 ≤ Marks.again e s P.t₁ := tr.nonneg _
  have h : P.N^(-A.ψ/20) ≤ primary e * Marks.again e s P.t₁ := by
    have one : 1 ≤ P.N := by linarith [reg.setup.n₃]
    have u := PairStage.peak reg.setup occ
    rcases occ with ⟨_,a⟩|a|⟨_,a⟩
    · have b := mul_le_mul u a (Real.rpow_nonneg P.hN.le _) p.le
      rwa [←Real.rpow_add P.hN,show -A.ψ/40 + -A.ψ/40 = -A.ψ/20 by ring] at b
    all_goals exact (Real.rpow_le_rpow_of_exponent_le one (by linarith [A.pp])).trans a
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos P.hN (γ+μ₁))
  rw [←Real.rpow_add P.hN]
  refine le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith [reg.setup.n₃] : 1 ≤ P.N) ?_)
    (h.trans ?_)
  · linarith [IntervalChord.scale.2]
  rw [Real.rpow_add P.hN]
  linarith only [mul_le_mul_of_nonneg_right l o]

end
end CoulombR12.PairFlight
