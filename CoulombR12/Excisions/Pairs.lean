import CoulombR12.Excisions.Pins

/-! All synchronized ordinary pin exclusions in J_exc. The reference time s may be the positive part of the heavy time. G may be nonmeasurable. -/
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

variable [∀ i, IsFiniteMeasure (ν i)]

def clusters (V : Type*) (δ : ℝ) : Set (V → RoughPin) :=
  {q | ∃ i j, j ≠ i ∧ |(q i).1 - (q j).1| ≤ δ}

theorem pairs (h : ∀ i, Density (ν i) H R) (m : ∀ i, ν i univ ≤ M)
    (p : 0 < R) (a T δ u : ℝ) :
    Measure.pi ν (clusters V δ) ≤
      (Fintype.card V:ℝ≥0∞)^2 * (cap V M * base H a T R δ u) := by
  have k := roughPi_path_close_times ν Finset.univ (δ:=δ) (fun _ => base H a T R δ u)
    (fun i _ t => window (h i) p a T δ t u)
  simp only [Finset.mem_univ,true_and] at k
  refine k.trans ?_
  let I := {ij : V × V // ij.1 ∈ Finset.univ ∧ ij.2 ∈ Finset.univ ∧ ij.2 ≠ ij.1}
  have c : Fintype.card I ≤ Fintype.card V^2 := by
    rw [sq, ←Fintype.card_prod]
    exact Fintype.card_le_of_injective (fun ij : I => ij.val) Subtype.val_injective
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun ij _ =>
    mul_le_mul_right (others m (ij:I).val.1) (base H a T R δ u))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm (base H a T R δ u)]
  exact mul_le_mul_left (by exact_mod_cast c) _

def bad (V : Type*) (s δ u : ℝ) : Set (V → RoughPin) :=
  clusters V δ ∪ {q | ∃ i, |(q i).1| ≤ δ ∨ |(q i).1-s| ≤ δ ∨ ‖(q i).2.2‖ ≤ u}

def count (V : Type*) [Fintype V] (M : ℝ≥0∞) :=
  ((Fintype.card V:ℝ≥0∞)^2 + 3 * Fintype.card V) * cap V M

theorem excision (h : ∀ i, Density (ν i) H R) (m : ∀ i, ν i univ ≤ M)
    (p : 0 < R) (up : 0 < u) (dp : 0 ≤ δ) (s : ℝ)
    {G : Set (V → RoughPin)} (support : ∀ q ∈ G, ∀ i, (q i).1 ∈ Icc (-a) T) :
    Measure.pi ν (G ∩ bad V s δ u) ≤
      count V M * H * coeff a T R * ENNReal.ofReal (δ+u^2) := by
  have sub : G ∩ bad V s δ u ⊆
      clusters V δ ∪ {q | ∃ i, q i ∈ excluded s δ a T u} := by
    rintro q ⟨g,y | ⟨i,y|y|y⟩⟩
    · exact .inl y
    · exact .inr ⟨i,.inl (.inl (by simpa [dates] using abs_le.mp y))⟩
    · exact .inr ⟨i,.inl (.inr (by
        obtain ⟨l,r⟩ := abs_le.mp y; exact ⟨by linarith,by linarith⟩))⟩
    · exact .inr ⟨i,.inr ⟨support q g i,mem_closedBall_zero_iff.mpr y⟩⟩
  refine (measure_mono sub).trans ((measure_union_le ..).trans
    ((add_le_add (pairs h m p a T δ u) (pins h m p up dp a T s)).trans_eq ?_))
  unfold count base
  ring

end
end CoulombR12.Excisions
