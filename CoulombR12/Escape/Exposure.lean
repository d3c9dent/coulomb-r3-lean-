import CoulombR12.Escape.Duration

/-! Uniform smallness of the integrated Jacobian at phase infinity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Escape
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open Returns (growth growth_pos)
open Exceptional (blockB)
open Shooting (speed)
open RankTest (matrix)
attribute [local irreducible] Density.J
set_option synthInstance.maxSize 8192

def size (P : Density T) (a : ℝ) (z : PhasePoint) (t : ℝ) :=
  ‖P.J t (P.move a t z).1‖

lemma continuous_size (P : Density T) (a : ℝ) (z : PhasePoint) :
    ContinuousOn (size P a z) (Icc 0 T) :=
  (P.cj.comp (continuousOn_id.prodMk (P.curve_cont a z).fst.continuousOn)
    (fun _ h => ⟨h,trivial⟩)).norm

def total (P : Density T) (a : ℝ) (z : PhasePoint) := ∫ t in Icc 0 T, size P a z t

lemma total_nn (P : Density T) (a : ℝ) (z : PhasePoint) : 0 ≤ total P a z :=
  integral_nonneg fun _ => norm_nonneg _

theorem split (P : Density T) (ha : a ∈ Icc 0 T) (dp : 0 < δ)
    (h : limit P R δ < ‖z‖)
    (b : ∀ t ∈ Icc 0 T, ∀ x : R3, R < ‖x‖ → ‖P.J t x‖ ≤ δ) :
    total P a z ≤ T*δ+2*δ*P.M := by
  obtain ⟨s,j⟩ := short P ha dp h
  let I := Icc (s-δ) (s+δ)
  let g := I.indicator (fun _ => P.M)
  have i : Integrable g := (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator
    measurableSet_Icc
  have n : ∀ t, 0 ≤ g t := indicator_nonneg (fun t _ => P.m_nonneg)
  have u : IntegrableOn (fun _ => δ) (Icc 0 T) := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have k : total P a z ≤ ∫ t in Icc 0 T, (δ+g t) := by
    apply setIntegral_mono_on ((continuous_size P a z).integrableOn_compact isCompact_Icc)
      (u.add i.integrableOn) measurableSet_Icc
    intro t ht
    change _ ≤ δ + g t
    rcases le_or_gt ‖(P.move a t z).1‖ R with x|x
    · rw [show g t = P.M from indicator_of_mem (j t ht x) _]
      exact (P.bj _ ht _).trans (le_add_of_nonneg_left dp.le)
    exact (b _ ht _ x).trans (le_add_of_nonneg_right (n _))
  rw [integral_add u i.integrableOn,setIntegral_const,smul_eq_mul,Real.volume_real_Icc,
    sub_zero,max_eq_left (ha.1.trans ha.2)] at k
  apply k.trans
  apply add_le_add le_rfl
  apply (setIntegral_le_integral i (Eventually.of_forall n)).trans_eq
  rw [show g = I.indicator (fun _ => P.M) from rfl,integral_indicator measurableSet_Icc,
    setIntegral_const,smul_eq_mul,Real.volume_real_Icc,max_eq_left (by linarith : 0 ≤ s+δ-(s-δ))]
  ring

theorem small (P : Density T) (ht : 0 ≤ T) (p : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ a ∈ Icc 0 T, ∀ z : PhasePoint, R < ‖z‖ → total P a z ≤ ε := by
  have k := P.m_nonneg
  let δ := ε/(T+2*P.M+1)
  have dp : 0 < δ := by unfold δ;positivity
  obtain ⟨R,_,j⟩ := Gauss.small P dp
  refine ⟨max 1 (limit P R δ),zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro a ha z h
  apply (split P ha dp ((le_max_right ..).trans_lt h) j).trans
  have m : δ*(T+2*P.M+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

end
end CoulombR12.Escape
