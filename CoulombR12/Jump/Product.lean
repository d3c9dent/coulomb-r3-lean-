import CoulombR12.Jump.Space
import CoulombR12.Jump.Sphere

/-! Phase concentration with independent incoming velocity and hard rotation. No transversality assumption concerns the outgoing leg. -/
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

def phase (k : Fork.Leg P) (σ : ℝ) (j : R3) (e : R3 × SO) : PhasePoint :=
  k.parent e.1 σ + (0,matrix e.2 j)

theorem phase_cont (k : Fork.Leg P) (h : σ ∈ Icc 0 T) (j : R3) :
    Continuous (phase k σ j) :=
  ((incoming k h).comp continuous_fst).add
    (continuous_const.prodMk ((cont.comp continuous_snd).clm_apply continuous_const))

def price (P : Density T) (R : ℝ) := 1024 * Fork.price (Fork.remainder P) R

theorem price_nn (P : Density T) (tn : 0 ≤ T) (rn : 0 ≤ R) : 0 ≤ price P R :=
  mul_nonneg (by norm_num) (Fork.price_nn (Fork.remainder_nn P tn) rn)

theorem phase_cost (h : σ ∈ Icc 0 T) (dp : 0 < δ) (du : δ ≤ 1)
    (rn : 0 ≤ R) (pp : 0 < p) (large : δ^6 ≤ ‖j‖)
    (m : MeasurableSet U) (g : ∀ e ∈ U, e.1 ∈ good k σ R δ)
    (u : ∀ e ∈ U, dist (phase k σ j e) z ≤ p) :
    ((roughPinVelocityLaw R).prod haar) U ≤ ENNReal.ofReal (price P R*p^5 / δ^19) := by
  have i (e : R3 × SO) (he : e ∈ U) :
      dist (k.parent e.1 σ).1 z.1 ≤ p ∧
      dist (matrix e.2 j) (z.2-(k.parent e.1 σ).2) ≤ p := by
    have b := u e he
    rw [Prod.dist_eq,max_le_iff] at b
    simp only [phase,Prod.fst_add,add_zero,Prod.snd_add] at b
    refine ⟨b.1,?_⟩
    rw [dist_eq_norm,show matrix e.2 j - (z.2-(k.parent e.1 σ).2) =
      (k.parent e.1 σ).2+matrix e.2 j - z.2 by abel,←dist_eq_norm]
    exact b.2
  have w (v : R3) (_ : v ∈ near k σ R δ p z.1) :
      haar (Prod.mk v ⁻¹' U) ≤ ENNReal.ofReal (1024 / δ^12 * p^2) :=
    (measure_mono (fun r hr => (i (v,r) hr).2)).trans (ball large dp pp.le (z.2-(k.parent v σ).2))
  refine (Fork.rows m (near_meas k h R δ p z.1) (fun e he => ⟨g e he,(i e he).1⟩) w).trans
    ((mul_le_mul_right (space k h dp du rn pp z.1) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold price
  field_simp


end
end CoulombR12.Jump
