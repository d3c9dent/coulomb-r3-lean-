import CoulombR12.Comparison.Observed
import CoulombR12.Angles.Uniform

/-! The physical speed used by the hard law may be the pin speed at any signed date. Transfer the cell profile without replacing it by the initial speed. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Comparison
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

variable (w : Check F S c d D C n)
  (h : Stopped F r₁ u₀ D₀ Z Λ (monitor F S c d D m n) hn hc x)

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

def slope (A : Calibration F.base) := A.c / A.Cq

theorem slope_pos (A : Calibration F.base) : 0 < slope A :=
  div_pos A.cp (zero_lt_one.trans_le A.cq)

theorem lower (k : A.Applies e) (t : ℝ) (sn : 0 ≤ B.t₁) :
    Passages.Lower (e.hatQ t) (slope A) (B.r e.left e.right) B.t₁ (cell T F.C) := by
  obtain ⟨f,_,a,_,b,_,m,_⟩ := k
  have j : min B.t₁ (max t 0) ∈ Icc 0 B.t₁ :=
    ⟨le_min sn (le_max_right ..),min_le_left ..⟩
  have q : e.hatQ t ≤ f.Cq*f.Q := (f.hq _ j).2
  change f.lag = cell T F.C at m
  rw [←m]
  intro u hu v hv p h
  refine le_trans ?_ (f.law.low u hu v hv p h)
  rw [slope,←a,←b,div_mul_eq_mul_div,div_le_iff₀ (zero_lt_one.trans_le f.hCq)]
  have r := (f.hsep _ hu).le
  have d := mul_le_mul_of_nonneg_right q (abs_nonneg (v-u))
  have y := le_mul_of_one_le_left r f.hCq
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [d,y]) f.hc.le

theorem relative (q : s(e.left,e.right) = s(i,j)) {X Y : R3}
    (x : dist X (B.x i t) ≤ error n) (y : dist Y (B.x j t) ≤ error n)
    (p : 2*error n ≤ (n:ℝ)^Jump.snapExp) :
    B.r e.left e.right t ≤ dist X Y + (n:ℝ)^Jump.snapExp := by
  have h : B.r e.left e.right t = dist (B.x i t) (B.x j t) := by
    unfold GroupSystem.r
    rw [← dist_eq_norm]
    rcases Sym2.eq_iff.mp q with ⟨l,r⟩ | ⟨l,r⟩
    · rw [l,r]
    rw [l,r,_root_.dist_comm]
  rw [h]
  rw [_root_.dist_comm] at x
  exact (dist_triangle _ X _).trans
    ((add_le_add x ((dist_triangle _ Y _).trans (add_le_add le_rfl y))).trans
      (by linarith only [p]))


end
end CoulombR12.Comparison
