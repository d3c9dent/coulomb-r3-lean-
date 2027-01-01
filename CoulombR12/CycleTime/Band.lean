import CoulombR12.CycleTime.Project

/-! Short part of the two-date integral at a prescribed lag scale. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTime
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong
open CoulombR3.Section2.Background
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}
open Returns.Chart (Twin Dates gap record record_of_hit record_meas record_finite)
variable {D B η κ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ} {z : Twin}
variable {l h b w f v : V} {m J A L D₁ δ : ℝ}

def band (a T C d p q r u : ℝ) : Set Dates :=
  far a T d p q r u ∩ {x | |x.2 - x.1| ≤ C*d}

lemma band_m : MeasurableSet (band a T C d p q r u) :=
  far_m.inter (measurableSet_le (measurable_snd.sub measurable_fst).abs measurable_const)

lemma width (F : FlowData a T) (cp : 0 < C) (dp : 0 < d) :
    volume (band a T C d p q r u) ≤ ENNReal.ofReal (4*C*d) := by
  rw [Measure.volume_eq_prod,Measure.prod_apply band_m]
  have e : ENNReal.ofReal (4*C*d) = ENNReal.ofReal (2*C*d) * volume (Icc (-1:ℝ) 1) := by
    rw [Real.volume_Icc,← ENNReal.ofReal_mul (by positivity)]
    congr 1;ring
  rw [e,←lintegral_indicator_const measurableSet_Icc]
  apply lintegral_mono
  intro s
  dsimp only
  have sub (t : ℝ) (h : (s,t) ∈ band a T C d p q r u) :
      s ∈ Icc (-1:ℝ) 1 ∧ t ∈ Icc (s-C*d) (s+C*d) := by
    have x : s ∈ Icc (-a) T := h.1.1.1
    have y : |t-s| ≤ C*d := h.2
    rw [abs_le] at y
    exact ⟨⟨by linarith [x.1,F.haT,F.hT],x.2.trans F.hT⟩,by constructor <;> linarith⟩
  by_cases b : s ∈ Icc (-1:ℝ) 1
  · rw [indicator_of_mem b]
    exact (measure_mono (fun t h => (sub t h).2)).trans_eq (by rw [Real.volume_Icc];congr 1;ring)
  rw [indicator_of_notMem b,show Prod.mk s ⁻¹' band a T C d p q r u = ∅ from
    Set.eq_empty_of_forall_notMem fun t h => b (sub t h).1,measure_empty]

def nearBand (F : FlowData a T) (C d p q r u : ℝ) :=
  band a T C d p q r u ∩ {x | |x.2 - x.1| ≤ Local.localTime F.toDensity.M}

theorem near_cost {p' q' r' u' : ℝ} (F : FlowData a T) (H : Force T) (m : MeasurableSet K)
    (cp : 0 < C) (dp : 0 < d) (rp : 0 < R) (v : volume K ≤ ENNReal.ofReal R)
    (p₁ : 0 < p) (q₁ : 0 < q) (p₂ : 0 < r) (q₂ : 0 < u) :
    (∫⁻ t in nearBand F C d p' q' r' u', energy K (orbit F.toDensity H) p q r u t) ≤
      ENNReal.ofReal ((4*C*fee R)/(d^2*(q*u)^3)) := by
  have e : MeasurableSet (nearBand F C d p' q' r' u') :=
    band_m.inter (measurableSet_le (measurable_snd.sub measurable_fst).abs measurable_const)
  have a : volume (nearBand F C d p' q' r' u') ≤ ENNReal.ofReal (4*C*d) :=
    (measure_mono inter_subset_left).trans (width F cp dp)
  have b : 0 < fee R := fee_pos rp
  refine le_trans (b:=∫⁻ _ in nearBand F C d p' q' r' u',
    ENNReal.ofReal (fee R/(d*q*u)^3)) ?_ ?_
  · exact lintegral_mono_ae ((ae_restrict_mem e).mono fun t h =>
      CycleLocal.short F H m h.1.1.1.1 h.1.1.1.2 dp h.1.1.2.1 h.2 v p₁ q₁ p₂ q₂)
  rw [setLIntegral_const]
  refine (mul_le_mul' le_rfl a).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply congrArg _
  field_simp


end
end CoulombR12.CycleTime
