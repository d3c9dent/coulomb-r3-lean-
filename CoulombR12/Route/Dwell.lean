import CoulombR12.Route.Exit
import CoulombR12.Passages.Cells

/-! Time spent close to a hard pair. On each short cell the later witness controls any earlier date, with no measurability or attainment assumption on a maximal prefix. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Route
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {i j v w x y z o : V}
    {a T D R s t u r δ η : ℝ} {p q : V → RoughPin} {E : Set (V → RoughPin)}
    {e : RoughPin × RoughPin}
variable {M c A : ℝ≥0∞} {ν : V → Measure RoughPin} [∀ x, IsFiniteMeasure (ν x)]
    {m n : Measure R3} [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    {g : (V → RoughPin) → RoughVertexForces V (-a) T}
    {free : V → Prop} [DecidablePred free] {k : ℕ}

variable {B : RoughSpatialField} {N L K r₀ : ℝ}

open Returns
variable {P : Density T} {C : ℝ} {U : Set (RoughPin × RoughPin)}

variable {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)] {c' : Sym2 V} {H : SimpleGraph V}



variable {ℓ κ Q : ℝ} {μ₀ : Measure RoughPin} {S : Set RoughPin} {f : ℝ → ℝ}

def span (κ N : ℝ) := (2/κ) * (N^Jump.snapExp / roughDelta N)

theorem separation (dp : 0 < roughDelta N) (kp : 0 < κ)
    (b : Passages.Lower Q κ f s ℓ) (nn : ∀ t ∈ Icc 0 s, 0 ≤ f t)
    (q : roughDelta N ≤ Q) (h : t ∈ Icc 0 s) (j : u ∈ Icc 0 s)
    (i : |t-u| ≤ ℓ) (l : f t ≤ 2*N^Jump.snapExp)
    (r : f u ≤ 2*N^Jump.snapExp) : |t-u| ≤ span κ N := by
  have main : κ*(Q*|t-u|) ≤ 2*N^Jump.snapExp := by
    rcases le_total (f u) (f t) with e|e
    · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (nn _ j)) kp.le).trans
        ((b u j t h i e).trans l)
    rw [abs_sub_comm] at i ⊢
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (nn _ h)) kp.le).trans
      ((b t h u j i e).trans r)
  have a := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q
    (abs_nonneg (t-u))) kp.le).trans main
  rw [span,div_mul_div_comm,le_div_iff₀ (mul_pos kp dp)]
  linarith only [a]

def cell_cost (T ℓ κ N : ℝ) (A : ℝ≥0∞) :=
  (Passages.count T ℓ : ℝ≥0∞) * (A * ENNReal.ofReal (2*span κ N))

theorem cover_cost (lp : 0 < ℓ) (b : Jump.Clock μ₀ A)
    (t : ∀ e ∈ S, e.1 ∈ Icc 0 T)
    (j : ∀ e ∈ S, ∀ w ∈ S, e.1 ≤ w.1 → |e.1-w.1| ≤ ℓ → |e.1-w.1| ≤ span κ N) :
    μ₀ S ≤ cell_cost T ℓ κ N A := by
  let F := Finset.range (Passages.count T ℓ)
  let B (k : ℕ) := {e ∈ S | e.1 ∈ Passages.block ℓ k}
  have sub : S ⊆ ⋃ k ∈ F, B k := by
    intro e he
    obtain ⟨k,l,h⟩ := Passages.cover le_rfl lp (t e he)
    exact mem_iUnion₂.mpr ⟨k,l,he,h⟩
  have one (k : ℕ) : μ₀ (B k) ≤ A * ENNReal.ofReal (2*span κ N) := by
    rcases (B k).eq_empty_or_nonempty with h|⟨z,u⟩
    · rw [h,measure_empty]; exact bot_le
    have y := b.cost (S:=Icc (z.1-span κ N) (z.1+span κ N)) measurableSet_Icc
    rw [Real.volume_Icc,show z.1+span κ N-(z.1-span κ N) = 2*span κ N by ring] at y
    refine (measure_mono ?_).trans y
    intro w g
    have v : |w.1-z.1| ≤ span κ N := by
      rcases le_total w.1 z.1 with e|e
      · exact j w g.1 z u.1 e (Passages.width u.2 g.2)
      rw [abs_sub_comm]
      exact j z u.1 w g.1 e (Passages.width g.2 u.2)
    rw [abs_le] at v
    exact ⟨by linarith [v.1],by linarith [v.2]⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le F B).trans
    ((Finset.sum_le_sum fun i _ => one i).trans_eq ?_))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
  rfl


end
end CoulombR12.Route
