import CoulombR12.Triangle.Price

/-! Any triangle with a true shorter witness is covered by the two exceptional strips and the launches of a single longer witness. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Triangle
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
open Comparison (monitor Check Represents Grouped region)
open LaunchTest (fine tolerance)
attribute [local irreducible] Density.move
variable {n k m : ℕ} {a T D R C L N c s t r d ℓ κ K α β γ : ℝ}
    {F : FlowData a T} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
    {P : GroupSystem n} {w : Coordinates.Range} {A : Graph.Settings}
    {Λ : Finset ℝ} {D₀ Z : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {H : SimpleGraph (Fin n)} {i j : Fin n}
    {chk : Check F S c d D 0 n}
open ChordData (sharp floorV)
open TreeVolume (here spanR)
open VelocityPath (Smooth errorFee)
open ChordFlight (fee fee₀ Near)
variable {cal : Passages.Angles.Calibration F.base} {b l : ℕ} {χ : ℝ}
    {Q : GroupSystem n} {o : Fin n} {e : RoughPin} {y : PhasePoint}
    {V : ℝ → R3} {X : ℝ → PhasePoint}
open FineGate (Sizes Fit Pass gate clamp delay sweep narrow wide)
open Passages.Angles (Calibration)
open ChordData (Pin Close)
variable {Y : ℝ → PhasePoint} {μ : Measure R3} {U : Set RoughPin}
    (pn : Sizes F w Z α k b l n)

def cut (n : ℕ) := Route.low (ChordData.slow n)

lemma clear (nn : 1 ≤ (n:ℝ)) (p : Pin P i j e) (m : e ∉ cut n) :
    ChordData.Late P i j e := by
  have r := ChordData.slow_pos (zero_lt_one.trans_le nn)
  have s : 0 ≤ e.1 := le_of_not_gt fun h => m <| Route.early (fun c => (p.1 c).trans
    (pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Real.rpow_le_rpow_of_exponent_le
      nn (by norm_num)) _)) h r
  exact p.2 s (le_of_not_gt (fun f => m (Or.inr ⟨trivial,trivial,mem_closedBall_zero_iff.mpr f.le⟩)))

variable (u : Trace chk w cal α m i j o P e)
    (before : P.t₁ ≤ Q.t₁)
    (same : common P Q j o)
    (pre : (gate chk m).Prefix (clamp Q j) 0 V Q.t₁)
    (te : EqOn V (Q.x o) (Icc 0 Q.t₁))
    (aim : ∀ t ∈ Icc 0 Q.t₁, dist (history Q t o) (Y t) ≤ sharp n)
    (base : (n:ℝ)^(-(1/3:ℝ)) ≤ C)
    {I : Set ℝ} (thin : ∀ t ∈ Icc 0 Q.t₁, Q.r j o t ≤ C*narrow n → t ∈ I)

include pn u before same pre te aim base thin in
lemma cover :
    e ∈ cut n ∪ Prod.fst ⁻¹' I ∪ (Fork.launch ⁻¹' bad w chk m (clamp Q j) Y V ∩ Route.phys T) := by
  by_cases h : e ∈ cut n
  · exact .inl (.inl h)
  have d := clear pn.nn u.reading h
  by_cases f : Q.r j o e.1 ≤ C*narrow n
  · exact .inl (.inr (thin e.1 ⟨d.time.1,d.time.2.trans before⟩ f))
  refine .inr ⟨?_,⟨d.time.1,d.time.2.trans u.bd.1.2⟩,trivial⟩
  obtain ⟨t,ht,h,k⟩ := u.chord
  rcases le_total (ChordData.floorV n) ‖P.vRel i o t‖ with v|v
  · exact .inr (FineGate.fast chk pn d u.free u.bd before same.1 same.2 u.init pre te base
      (lt_of_not_ge f) ht (ChordData.strong_at pn.nn k v))
  exact .inl (FineGate.slow pn d u.free u.bd before same.1 same.2 aim ht h v)

end
end CoulombR12.Triangle
