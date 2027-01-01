import CoulombR12.Excisions.Window

/-! Union bound over the ordinary pins with unrestricted masses of all other edges. No probability normalization is imposed on the pin measures. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.Excisions
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
variable {V : Type*} [Fintype V] {ν : V → Measure RoughPin}
  {ρ : Measure RoughPin} {a T R s t D δ r u : ℝ} {H M : ℝ≥0∞}

def base (H : ℝ≥0∞) (a T R δ u : ℝ) :=
  H * coeff a T R * ENNReal.ofReal (δ+u^2)

lemma window (h : Density ρ H R) (p : 0 < R) (a T δ s u : ℝ) :
    ρ (dates s δ) ≤ base H a T R δ u :=
  (date h p a T δ s).trans <| mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))) _

lemma single (h : Density ρ H R) (p : 0 < R) (up : 0 < u) (dp : 0 ≤ δ) (a T s : ℝ) :
    ρ (excluded s δ a T u) ≤ 3 * base H a T R δ u := by
  have q := (low h p up a T).trans (show _ ≤ base H a T R δ u from
    mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left dp)) _)
  refine (measure_union_le ..).trans ((add_le_add ((measure_union_le ..).trans
    (add_le_add (window h p a T δ 0 u) (window h p a T δ s u))) q).trans_eq ?_)
  ring



def cap (V : Type*) [Fintype V] (M : ℝ≥0∞) := (max M 1)^(Fintype.card V)

lemma others (m : ∀ i, ν i univ ≤ M) (i : V) :
    ∏ v ∈ Finset.univ.erase i, ν v univ ≤ cap V M := by
  refine (Finset.prod_le_prod (s:=Finset.univ.erase i)
    (fun j _ => (m j).trans (le_max_left M 1))).trans ?_
  rw [Finset.prod_const]
  exact pow_le_pow_right₀ (le_max_right ..) (Finset.card_le_univ _)

theorem pins [∀ i, IsFiniteMeasure (ν i)] (h : ∀ i, Density (ν i) H R) (m : ∀ i, ν i univ ≤ M)
    (p : 0 < R) (up : 0 < u) (dp : 0 ≤ δ) (a T s : ℝ) :
    Measure.pi ν {q | ∃ i, q i ∈ excluded s δ a T u} ≤
      (Fintype.card V:ℝ≥0∞) * (cap V M * (3*base H a T R δ u)) := by
  refine (roughTree_badPin_union ν (fun _ => _) (fun _ => measurable ..)
    (fun _ => _) (fun i => single (h i) p up dp a T s)).trans ?_
  refine (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => mul_le_mul_left (others m i) (3*base H a T R δ u))).trans_eq ?_
  simp [nsmul_eq_mul]

end
end CoulombR12.Excisions
