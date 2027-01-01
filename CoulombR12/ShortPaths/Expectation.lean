import CoulombR12.ShortPaths.Closed

/-! Expectation of the number of hit lists for any family of distinct internal-label assignments in the original iid sample. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ShortPaths
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Fan
open scoped Initial
variable {B : IntervalBackground} {s b N K D L R : ℝ} {J : Set ℝ} {k : ℕ}
    {X Y Z : ℝ → PhasePoint} {ι : Type} {Q : ι → ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

open PathProduct
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

def draw (S : CharacteristicSample B.toVlasovBackground n Ω) (f : Fin k ↪ Fin n) (ω : Ω) :=
  fun i => S.Z (f i) ω

def count (S : CharacteristicSample B.toVlasovBackground n Ω) (L : Finset (Fin k ↪ Fin n))
    (s b : ℝ) (X Y : ℝ → PhasePoint) (ω : Ω) : ℝ :=
  ∑ f ∈ L, (draw S f ⁻¹' allHits B s b X Y k).indicator (fun _ => (1:ℝ)) ω

theorem iid (S : CharacteristicSample B.toVlasovBackground n Ω) (f : Fin k ↪ Fin n) :
    MeasurePreserving (draw S f) S.P (law B k) := by
  refine ⟨Measurable.of_eval (fun i => S.hZ_meas (f i)),?_⟩
  exact ((S.hZ_iIndep.precomp f.injective).map_fun_eq_pi_map
    fun i => (S.hZ_meas (f i)).aemeasurable).trans
    (congrArg Measure.pi (funext fun i => S.hZ_law (f i)))

theorem expectation (S : CharacteristicSample B.toVlasovBackground n Ω)
    (L : Finset (Fin k ↪ Fin n)) (hs : s ∈ Icc 0 B.T) (x : Track s b R X) (y : Track s b R Y) :
    (∫ ω, count S L s b X Y ω ∂S.P) = L.card * (law B k).real (allHits B s b X Y k) := by
  have m := measurable (k:=k) hs x y
  have meas (f : Fin k ↪ Fin n) := m.preimage (iid S f).measurable
  let _ : IsProbabilityMeasure S.P := S.hP
  unfold count
  rw [integral_finsetSum L fun f _ => (integrable_const (1:ℝ)).indicator (meas f)]
  have term (f : Fin k ↪ Fin n) :
      (∫ ω, (draw S f ⁻¹' allHits B s b X Y k).indicator (fun _ => (1:ℝ)) ω ∂S.P) =
        (law B k).real (allHits B s b X Y k) := by
    rw [integral_indicator (meas f), setIntegral_const,smul_eq_mul,mul_one]
    exact congrArg ENNReal.toReal ((iid S f).measure_preimage m.nullMeasurableSet)
  simp_rw [term]
  rw [Finset.sum_const,nsmul_eq_mul]

theorem lists (L : Finset (Fin k ↪ Fin n)) : (L.card : ℝ) ≤ (n : ℝ)^k := by
  have a := Fintype.card_le_of_injective
    (fun f : Fin k ↪ Fin n => (f : Fin k → Fin n)) (fun _ _ h => Embedding.ext fun i => congrFun h i)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at a
  exact_mod_cast (Finset.card_le_univ L).trans a

end
end CoulombR12.ShortPaths
