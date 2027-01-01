import CoulombR12.FineGate.Lag

/-! A small relative velocity forces a full-phase almost meeting with a path of bounded velocity variation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FineGate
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
variable {n k m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ}
    {F : FlowData a T} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
    {P : GroupSystem n} {w : Coordinates.Range} {A : Graph.Settings}
    {Λ : Finset ℝ} {D₀ Z : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {H : SimpleGraph (Fin n)} {i j : Fin n}
    (chk : Check F S c d D 0 n)
    (tr : Stopped F w A D₀ Z Λ (monitor F S c d D m n) hn hc x)
    (repr : Represents F k D m) (gr : Grouped F k P H)

open ChordData (sharp floorV)
open TreeVolume (here spanR)
open VelocityPath (Smooth errorFee)
open ChordFlight (fee fee₀ Near)
variable {cal : Passages.Angles.Calibration F.base} {b l : ℕ} {χ : ℝ}
    {Q : GroupSystem n} {o : Fin n} {e : RoughPin} {y : PhasePoint}
    {V : ℝ → R3} {X : ℝ → PhasePoint}
variable (pn : Sizes F w Z α k b l n)
    (stop : P.t₁ ≤ T) (late : ChordData.Late P i j e)
    (sm : Smooth F w P i (boxScaleP0 n α))
variable (bd : Fit P T (spanR F.base w.β))
    (m₀ : P.t₁ ≤ Q.t₁)
    (x₀ : Near P Q j (sharp n))
    (y₀ : Near P Q o (sharp n))
    (init : history P 0 i ∈ Initial.inner F S n)
    (pre : (gate chk m).Prefix (clamp Q j) 0 V Q.t₁)
    (te : EqOn V (Q.x o) (Icc 0 Q.t₁))
    (aim : ∀ t ∈ Icc 0 Q.t₁, dist (history Q t o) (X t) ≤ sharp n)
    (base : AnchorPath.Pair cal Q j o C)
    (apart : C*narrow n < Q.r j o e.1)

include pn late sm bd m₀ x₀ y₀ aim in
lemma slow (ht : t ∈ Icc 0 P.t₁) (hit : P.r i o t ≤ here n)
    (low : ‖P.vRel i o t‖ ≤ floorV n) :
    Fork.launch e ∈ SlowLaunch.meet F.toDensity (clamp Q j) X (sweep n) := by
  have g := transfer pn bd.1.2 late sm (parent_at x₀ m₀ late.time) ht
  have m : sharp n ≤ floorV n :=
    Real.rpow_le_rpow_of_exponent_le pn.nn (by norm_num)
  have u := g.trans (mul_le_mul_of_nonneg_left m
    (zero_le_one.trans (margin_one F.toDensity)))
  have p : dist (history P t i) (history P t o) ≤ floorV n := by
    rw [dist_eq_norm,Prod.norm_def]
    exact max_le (hit.trans (Real.rpow_le_rpow_of_exponent_le pn.nn (by norm_num))) low
  have r := (near_at y₀ m₀ ht).trans m
  have q := (aim _ ⟨ht.1,ht.2.trans m₀⟩).trans m
  refine ⟨⟨late.time.1,late.time.2.trans bd.1.2⟩,t,⟨ht.1,ht.2.trans bd.1.2⟩,?_⟩
  exact (dist_triangle ..).trans ((add_le_add u ((dist_triangle ..).trans (add_le_add p
    ((dist_triangle ..).trans (add_le_add r q))))).trans (by linarith only [pn.cheap]))

end
end CoulombR12.FineGate
