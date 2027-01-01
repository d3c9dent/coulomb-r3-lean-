import CoulombR12.Excisions.Pairs
import CoulombR12.LaunchPrice.Powers

/-! Exact powers and positive part of the anchor date in the exceptional contribution. The good complement separates every pair of distinct ordinary edges. -/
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

open LaunchPrice (cut)
open Initial (ud)

def gap (N : ℝ) := N^(-(1/100:ℝ))
def radius (N : ℝ) := N^(-(48/100:ℝ))

theorem scales (N : ℝ) : gap N = N^(-(1/100:ℝ)) ∧ cut N = N^(-ud) ∧
    radius N = N^(-(48/100:ℝ)) := ⟨rfl,rfl,rfl⟩

theorem actual [∀ i, IsFiniteMeasure (ν i)] {N : ℝ} (np : 0 < N) (h : ∀ i, Density (ν i) H R)
    (m : ∀ i, ν i univ ≤ M) (p : 0 < R) (s : ℝ) {G : Set (V → RoughPin)}
    (support : ∀ q ∈ G, ∀ i, (q i).1 ∈ Icc (-a) T) :
    Measure.pi ν (G ∩ bad V (max s 0) (gap N) (cut N)) ≤
      count V M * H * coeff a T R * ENNReal.ofReal (N^(-(1/100:ℝ))+N^(-2*ud)) := by
  have q : (cut N)^2 = N^(-2*ud) := by
    rw [cut,←Real.rpow_mul_natCast np.le]
    norm_num
    ring_nf
  rw [←q]
  exact excision h m p (Real.rpow_pos_of_pos np (-ud) : 0 < cut N)
    (Real.rpow_nonneg np.le _ : 0 ≤ gap N) (max s 0) support

omit [Fintype V] in
theorem outside {q : V → RoughPin} (h : q ∉ bad V s δ u) (i : V) :
    δ < |(q i).1| ∧ δ < |(q i).1-s| ∧ u < ‖(q i).2.2‖ ∧
    ∀ j, j ≠ i → δ < |(q i).1-(q j).1| :=
  ⟨lt_of_not_ge (fun b => h (.inr ⟨i,.inl b⟩)),
    lt_of_not_ge (fun b => h (.inr ⟨i,.inr (.inl b)⟩)),
    lt_of_not_ge (fun b => h (.inr ⟨i,.inr (.inr b)⟩)),
    fun j ne => lt_of_not_ge (fun b => h (.inl ⟨i,j,ne,b⟩))⟩

end
end CoulombR12.Excisions
