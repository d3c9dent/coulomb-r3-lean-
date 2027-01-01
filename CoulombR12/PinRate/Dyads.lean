import CoulombR12.PinRate.Law

/-! A two-coordinate dyadic partition between inverse square and linear scales. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PinRate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
open CoulombR3.Section3 CoulombR3.Section2.Background
open TreeVolume (pre free bridge bridgeScale bridgeReach spanR infR boundsR)
open RelativeDate (width scale)
open KeplerVolume (Sample)
open Coordinates.Range (Branch)
open Volume (paired tagged laws)
open FirstEquality (power power_plus power_le)
attribute [local irreducible] Density.move
variable {n : ℕ} {N T a c R p q Q v τ C d L M : ℝ} {z : PhasePoint} {u : RoughPin}
    {B : VlasovBackground} {F : FlowData a T} {A : Graph.Settings}
    {w : Coordinates.Range} {cal : Calibration B} {H : Full n}
    {br : Branch H} {j : TreeVolume.Ed br} {J : Set (Sym2 (Fin n))}
    {sh : Volume.Shell br} {Y : Set Sample} {K : ℝ≥0∞}
    {W : Returns.Weights} {S : Returns.Threshold W (Initial.law F.extended)}
    {U : Returns.Force T} {o : Bool}

abbrev Grid (n : ℕ) := BlockCost.Code (n^3)

def count (n : ℕ) (τ : ℝ) := (Fintype.card (Grid n):ℝ≥0∞) ≤ power n τ

theorem counted (tp : 0 < τ) : ∀ᶠ n : ℕ in atTop, count n τ := by
  have a : Tendsto (fun n : ℕ => n^3) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_self_pow (by norm_num) _) tendsto_id
  filter_upwards [a.eventually (BlockCost.count (by positivity : 0 < τ/3))] with n h
  change (Fintype.card (Grid n):ℝ≥0∞) ≤ power (n^3) (τ/3) at h
  rw [FirstEquality.power,Nat.cast_pow,←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg n)] at h
  push_cast at h
  rwa [show (3:ℝ)*(τ/3) = τ by ring] at h

def dyad (n : ℕ) (i : Selection.Scale (n^3)) := 2*Initial.dyad ((n:ℝ)^2)⁻¹ i.val

lemma choose (np : 0 < (n:ℝ)) (lo : ((n:ℝ)^2)⁻¹ ≤ q) (qu : q ≤ n) :
    ∃ i : Selection.Scale (n^3), q ∈ Icc (dyad n i/2) (dyad n i) := by
  have e : q ≤ ((n^3:ℕ):ℝ) * ((n:ℝ)^2)⁻¹ := qu.trans_eq (by rw [Nat.cast_pow];field_simp)
  obtain ⟨i,h⟩ := Selection.shell (p:=((n:ℝ)^2)⁻¹) (n:=n^3) (by rw [Nat.cast_pow];positivity)
    (by positivity) lo e
  refine ⟨i,?_⟩
  rw [dyad,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact h

def box (N p Q : ℝ) (Y : Set Sample) :=
  {z ∈ Y | width N z.2 ∈ Icc (p/2) p ∧ scale N z.2 ∈ Icc (Q/2) Q}

lemma dp (np : 0 < (n:ℝ)) (i : Selection.Scale (n^3)) : 0 < dyad n i := by
  unfold dyad Initial.dyad; positivity

theorem layers (μ : Measure Sample) (np : 0 < (n:ℝ)) (ct : count n τ)
    (e : ∀ y ∈ Y, scale n y.2 ≤ n)
    (each : ∀ p Q, 0 < p → 0 < Q → μ (box n p Q Y) ≤ K) :
    μ Y ≤ power n τ * K := by
  let u (i : Grid n) := box n (dyad n i.1) (dyad n i.2) Y
  have sub : Y ⊆ ⋃ i : Grid n, u i := by
    intro y h
    have a : width n y.2 ≤ scale n y.2 := le_max_left ..
    have b : ((n:ℝ)^2)⁻¹ ≤ width n y.2 := le_max_left ..
    obtain ⟨i,g⟩ := choose np b (a.trans (e y h))
    obtain ⟨j,l⟩ := choose np (b.trans a) (e y h)
    exact mem_iUnion.mpr ⟨(i,j),h,g,l⟩
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  apply le_trans (b:=∑ _ : Grid n, K)
  · exact Finset.sum_le_sum fun i _ => each _ _ (dp np i.1) (dp np i.2)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_left ct _

end
end CoulombR12.PinRate
