import CoulombR12.PairStage.Sufficient

/-! A visit far from the reading date triggers the fine launch test with target equal to the parent. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairFlight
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
open FineGate
open Triangle (cut bad pay common)
open ChordData (sharp)
variable (late : ChordData.Late P i j e)
    (sm : Smooth F w P i (boxScaleP0 n α))
    (bd : Fit P T (spanR F.base w.β))
    (m₀ : P.t₁ ≤ Q.t₁)
    (x₀ : Near P Q j (sharp n))
    (init : history P 0 i ∈ Initial.inner F S n)
    (pre : (gate chk m).Prefix (clamp Q j) 0 V Q.t₁)
    (te : EqOn V (Q.x j) (Icc 0 Q.t₁))

def ReturnsTo (P : GroupSystem n) (i j : Fin n) :=
  ∀ s : ℝ, ∃ t ∈ Icc 0 P.t₁, delay n ≤ |t-s| ∧ P.r i j t ≤ sharp n

structure Row (chk : Check F S c d D 0 n) (w : Coordinates.Range)
    (cal : Calibration F.base) (α : ℝ) (m : ℕ)
    (i j : Fin n) (P : GroupSystem n) (e : RoughPin) : Prop where
  ph : Physical P
  bd : Fit P T (spanR F.base w.β)
  free : Smooth F w P i (boxScaleP0 n α)
  init : history P 0 i ∈ Initial.inner F S n
  gate : Pass chk m P j j
  track : AnchorPath.Track w cal α P j
  reading : Pin P i j e
  again : ReturnsTo P i j

include pn late sm bd m₀ x₀ init pre te in
lemma enter (ht : t ∈ Icc 0 P.t₁) (hit : P.r i j t ≤ sharp n) (g : delay n ≤ |t-e.1|) :
    Fork.launch e ∈ (gate chk m).admitted (clamp Q j) 0 V (wide F w D) (delay n) (fine n) := by
  have ok (u : ℝ) (hu : u ∈ Icc 0 P.t₁) :=
    FineGate.transfer pn bd.1.2 late sm (parent_at x₀ m₀ late.time) hu
  have non := (ChordData.sharp_pos (zero_lt_one.trans_le pn.nn)).le
  have fee : FineGate.margin F.toDensity*sharp n ≤ Comparison.error n :=
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) non).trans pn.small).trans
      (Real.rpow_le_rpow_of_exponent_le pn.nn (by norm_num))
  have f := late.time
  have q : t ∈ Icc 0 Q.t₁ := ⟨ht.1,ht.2.trans m₀⟩
  refine ⟨Q.t₁,pre,⟨f.1,f.2.trans m₀⟩,?_,?_,t,q,g,?_⟩
  · have c := (ok _ f).trans fee
    rw [F.toDensity.move_self ⟨f.1,f.2.trans bd.1.2⟩,dist_eq_norm] at c
    have z := (norm_le_norm_sub_add _ _).trans (add_le_add c (bd.2 i _ f).1)
    have u : Comparison.error n ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos pn.nn (by norm_num)
    exact (norm_snd_le _).trans (z.trans (by unfold wide; linarith only [u,chk.dn]))
  · exact initial chk init ((ok 0 (left_mem_Icc.mpr bd.1.1)).trans fee)
  have a := ok t ht
  have b := near_at x₀ m₀ ht
  rw [Prod.dist_eq] at a b
  have y : dist (P.x i t) (P.x j t) ≤ sharp n := (dist_eq_norm ..).trans_le hit
  rw [te q]
  exact (dist_triangle _ (P.x i t) _).trans ((add_le_add (max_le_iff.mp a).1
    ((dist_triangle ..).trans (add_le_add y (max_le_iff.mp b).1))).trans
    (by linarith only [pn.small]))

end
end CoulombR12.PairFlight
