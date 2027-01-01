import CoulombR12.FineGate.Flight

/-! In a triangle a fast chord, away from the thin main-pair times, is separated from the launch by a positive power-scale lag. -/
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

def Fit (P : GroupSystem n) (T D : ℝ) :=
  P.t₁ ∈ Icc 0 T ∧ ∀ i, ∀ u ∈ Icc 0 P.t₁, ‖history P u i‖ ≤ D ∧
    ∀ v ∈ Icc 0 P.t₁, dist (P.x i u) (P.x i v) ≤ D*|u-v|

lemma fit (act : Restore.Actual F.base P) (bd : Binned.Bound F w A P) (hn : 3 ≤ n) :
    Fit P T (spanR F.base w.β) := by
  have h := act.ph
  refine ⟨⟨h.nn,act.stop⟩,fun i t ht => ⟨VelocityPath.bounded bd hn i ht,?_⟩⟩
  intro s hs
  rw [dist_eq_norm,P.hx_int i _ (h.zero.symm ▸ hs) _ (h.zero.symm ▸ ht)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun u e => ?_)
  have g := VelocityPath.bounded bd hn i (uIcc_subset_Icc hs ht (uIoc_subset_uIcc e))
  exact (norm_snd_le _).trans g

lemma near_at (m : Near P Q i r) (j : P.t₁ ≤ Q.t₁) (h : t ∈ Icc 0 P.t₁) :
    dist (history P t i) (history Q t i) ≤ r := m t ⟨h.1,le_min h.2 (h.2.trans j)⟩

lemma parent_at (m : Near P Q i r) (j : P.t₁ ≤ Q.t₁) (h : t ∈ Icc 0 P.t₁) :
    dist (clamp Q i t) (history P t i) ≤ r := by
  rw [clamp_eq i ⟨h.1,h.2.trans j⟩,dist_comm]
  exact near_at m j h

lemma delay_le (nn : 1 ≤ (n:ℝ)) : sharp n ≤ delay n :=
  Real.rpow_le_rpow_of_exponent_le nn (by norm_num)

lemma wide_one (chk : Check F S c d D 0 n) (w : Coordinates.Range) : 1 ≤ wide F w D := by
  unfold wide
  linarith only [chk.dn,(TreeVolume.boundsR F.base w.β).1]

lemma gap_time (z : Budget F w n)
    (bd : Fit P T (spanR F.base w.β)) (m : P.t₁ ≤ Q.t₁)
    (x : Near P Q j (sharp n)) (y : Near P Q o (sharp n))
    (base : (n:ℝ)^(-(1/3:ℝ)) ≤ C) (at₀ : C*narrow n < Q.r j o s)
    (hs : s ∈ Icc 0 P.t₁) (ht : t ∈ Icc 0 P.t₁)
    (a : P.r i j s ≤ sharp n) (b : P.r i o t ≤ sharp n) :
    delay n ≤ |t-s| := by
  have y₀ := near_at y m hs
  have x₀ := near_at x m hs
  rw [Prod.dist_eq] at x₀ y₀
  have p : dist (Q.x j s) (P.x j s) ≤ sharp n := (dist_comm ..).trans_le (max_le_iff.mp x₀).1
  have q : dist (P.x o s) (Q.x o s) ≤ sharp n := (max_le_iff.mp y₀).1
  have c : dist (P.x j s) (P.x i s) ≤ sharp n := by rw [dist_comm,dist_eq_norm]; exact a
  have d : dist (P.x i t) (P.x o t) ≤ sharp n := (dist_eq_norm ..).trans_le b
  have f := (bd.2 i s hs).2 t ht
  rw [abs_sub_comm] at f
  have g := (bd.2 o t ht).2 s hs
  have step := fun {x y z : R3} {a b : ℝ} (u : dist x y ≤ a) (v : dist y z ≤ b) =>
    (dist_triangle ..).trans (add_le_add u v)
  have hi := step p (step c (step f (step d (step g q))))
  rw [dist_eq_norm] at hi
  have lo := (z.lower.trans (mul_le_mul_of_nonneg_right base
    (Real.rpow_nonneg (Nat.cast_nonneg n) _))).trans_lt at₀
  have big := zero_le_one.trans (TreeVolume.boundsR F.base w.β).1
  by_contra! small
  change Q.r j o s ≤ _ at hi
  linarith only [hi,lo,delay_le z.nn,mul_le_mul_of_nonneg_left small.le big]

end
end CoulombR12.FineGate
