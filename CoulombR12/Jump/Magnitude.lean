import CoulombR12.Jump.Error

/-! The post-jump speed is controlled uniformly, before and after rotating. No bound on the value of the pulse at a point is needed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
open Rotation
variable {σ : ℝ} {k : Fork.Leg P} {S : Set R3} {j : R3} {r₁ : SO} {U : Set (R3 × SO)} {Z : ℝ → R3}
attribute [local irreducible] Force.go
variable {F : RoughPin → Force T} {e : RoughPin} {h f b₀ : ℝ}

def cap (P : Density T) (D C : ℝ) := D+P.M*T+3*C

theorem impulse_norm (i : Admits F e C h η δ) (dp : 0 < δ)
    (hn : 0 ≤ h) (hd : h ≤ δ) (s : signed h d) :
    ‖∫ u in e.1..e.1+d, (F e).g u‖ ≤ C :=
  intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    ((setIntegral_mono_set (F e).int.norm (Eventually.of_forall fun _ => norm_nonneg _)
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc (inside i dp)
        (date hn hd i.inside s))).eventuallySubset).trans i.mass)

theorem bound (P : Density T) (i : Admits F e C h η δ) (dp : 0 < δ)
    (hn : 0 ≤ h) (hd : h ≤ δ) (s : signed h d) (b : signed h f)
    (ha : a ∈ Icc 0 T) (v : ‖z.2‖ ≤ D) :
    ‖(jump (kick F d f e) (P.move a e.1 z)).2‖ ≤ cap P D C := by
  have k : ‖kick F d f e‖ ≤ 3*C :=
    (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add i.vel
      (impulse_norm i dp hn hd s))) (impulse_norm i dp hn hd b)).trans_eq (by ring))
  exact (norm_add_le ..).trans (add_le_add (P.speed ha (inside i dp) v) k)


end
end CoulombR12.Jump
