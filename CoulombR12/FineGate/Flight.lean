import CoulombR12.FineGate.Sizes

/-! A positive reading launches a free child from the true parent position with controlled error in full phase. -/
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

include pn stop sm in
lemma shift {L : ℝ} (hs : s ∈ Icc 0 P.t₁) (ht : t ∈ Icc 0 P.t₁)
    (y₀ : dist y (history P s i) ≤ L*sharp n) :
    dist (F.toDensity.move s t y) (history P t i) ≤
      (1+growth F.toDensity*(L+1))*sharp n := by
  have x := (sm _ hs).trans pn.free
  have v := (sm _ ht).trans pn.free
  rw [dist_comm] at v
  have a := ((F.toDensity.move_lipschitz ⟨hs.1,hs.2.trans stop⟩
    ⟨ht.1,ht.2.trans stop⟩).dist_le_mul ..).trans (mul_le_mul_of_nonneg_left
      ((dist_triangle ..).trans (add_le_add y₀ x)) (growth_pos _).le)
  rw [F.toDensity.move_comp F.origin ⟨hs.1,hs.2.trans stop⟩ ⟨ht.1,ht.2.trans stop⟩] at a
  change dist _ _ ≤ growth F.toDensity * (L*sharp n + sharp n) at a
  exact (dist_triangle ..).trans ((add_le_add a v).trans_eq (by ring))

include late in
lemma pin_phase {L : ℝ} (p : dist y (history P e.1 j) ≤ L*sharp n) :
    dist (y + e.2) (history P e.1 i) ≤ (L+2)*sharp n := by
  have z : dist e.2 (history P e.1 i - history P e.1 j) ≤ 2*sharp n :=
    (dist_eq_norm ..).trans_le late.phase
  have a := (dist_add_add_le ..).trans (add_le_add p z)
  rw [add_sub_cancel] at a
  exact a.trans_eq (by ring)

include late in
lemma zero_pos (p : dist (X e.1) (history P e.1 j) ≤ sharp n) :
    dist (Probe.origin X 0 e.1 e.2.2) (history P e.1 i) ≤ 6*sharp n := by
  have a := pin_phase late (L:=1) (by rwa [one_mul] : dist (X e.1) _ ≤ _)
  rw [Prod.dist_eq] at a p
  have r : dist (P.x j e.1) (P.x i e.1) ≤ sharp n := by
    rw [dist_comm,dist_eq_norm]
    exact late.near
  rw [Probe.origin_eq,add_zero,Prod.dist_eq]
  refine max_le ?_ ?_
  · exact (dist_triangle ..).trans ((add_le_add (max_le_iff.mp p).1 r).trans
      (by linarith only [show 0 ≤ sharp n from Real.rpow_nonneg (Nat.cast_nonneg n) _]))
  rw [add_comm]
  exact (max_le_iff.mp a).2.trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg n) _))

include pn stop late sm in
lemma transfer (p : dist (X e.1) (history P e.1 j) ≤ sharp n)
    (ht : t ∈ Icc 0 P.t₁) :
    dist (F.toDensity.move e.1 t (Probe.origin X 0 e.1 e.2.2))
      (history P t i) ≤ margin F.toDensity*sharp n :=
  (shift pn stop sm late.time ht (zero_pos late p)).trans_eq (by unfold margin;ring)

end
end CoulombR12.FineGate
