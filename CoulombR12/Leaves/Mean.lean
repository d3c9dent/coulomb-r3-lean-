import CoulombR12.Leaves.Kernel
import CoulombR3.Section3.StartMass

/-! An envelope over the original ATG tree records for arbitrary
two-phase kernels. The label count includes singleton trees. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open SimpleGraph Counting
namespace CoulombR12.Leaves
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V} {n m k : ℕ}
  {N R C L A B t r u : ℝ} {μ : Measure PhasePoint} [IsProbabilityMeasure μ]

open Start (Record inclusion labelRate graphFee)

def record (g : Kernel μ) (p : Record V k) :=
  g.product (inclusion p.1) p.2.1.val.edgeFinset

def cover (g : Kernel μ) (V : Type) [Fintype V] (k : ℕ) (x : V → PhasePoint) :=
  ∑ p : Record V k, record g p x

omit [IsProbabilityMeasure μ] in
theorem cover_meas (g : Kernel μ) (V : Type) [Fintype V] (k : ℕ) :
    Measurable (cover g V k) :=
  Finset.measurable_sum _ fun p _ => g.product_meas (inclusion p.1) p.2.1.val.edgeFinset

theorem bill (g : Kernel μ) (p : Record V k) :
    (∫⁻ x, record g p x ∂iid μ V) ≤ g.price ^ (Fintype.card p.1 - 1) := by
  have eq := p.2.1.2.card_edgeFinset
  rw [←eq,Nat.add_sub_cancel]
  exact g.integrate _ p.2.1.2 _ (Finset.Subset.refl _)

theorem mean (g : Kernel μ) (hn : 1 ≤ (n:ℝ)) (k : ℕ)
    (hp : 0 ≤ C) (p : g.price ≤ ENNReal.ofReal C) (fit : labelRate k * n * C ≤ 1/2) :
    (∫⁻ x, cover g (Fin n) k x ∂iid μ (Fin n)) ≤ ENNReal.ofReal (graphFee k * n) := by
  have t := Start.count_records (Fin n) k hp
  rw [Fintype.card_fin] at t
  have h := t.trans (Start.vertex_series n k hn hp fit)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h)
  have mr (u : Record (Fin n) k) : Measurable (record g u) := g.product_meas _ _
  unfold cover
  rw [lintegral_finsetSum _ (fun u _ => mr u),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => pow_nonneg hp _)]
  apply Finset.sum_le_sum
  intro u _
  rw [ENNReal.ofReal_pow hp]
  exact (bill g u).trans (pow_le_pow_left₀ bot_le p _)

theorem probability (g : Kernel μ) (hn : 1 ≤ (n:ℝ)) (k : ℕ)
    (hp : 0 ≤ C) (p : g.price ≤ ENNReal.ofReal C) (fit : labelRate k * n * C ≤ 1/2) (δ : ℝ) :
    iid μ (Fin n) {x | ENNReal.ofReal ((n:ℝ)^(1+δ)) ≤ cover g (Fin n) k x} ≤
      ENNReal.ofReal (graphFee k * (n:ℝ)^(-δ)) := by
  have np := zero_lt_one.trans_le hn
  have yp := Real.rpow_pos_of_pos np (1+δ)
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr yp)
    ENNReal.ofReal_ne_top).mp
  refine (mul_meas_ge_le_lintegral (cover_meas g (Fin n) k) _).trans ?_
  refine (mean g hn k hp p fit).trans ?_
  rw [← ENNReal.ofReal_mul yp.le]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc,mul_comm _ (graphFee k),mul_assoc,← Real.rpow_add np]
  norm_num
end
end CoulombR12.Leaves
