import CoulombR12.DatedPin.Apply
import CoulombR12.DatedPin.Joint
import CoulombR12.DatedPin.Shift

/-! Sufficient data for a separate marked measurement after projection. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DatedPin
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Returns.Chart Returns.Overlap
variable {T R d p Q B c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {n : ℕ}

open CoulombR3.Section2.Background MarkPins
variable {a s t u C D M r : ℝ} {F : FlowData a T} {z e x y : PhasePoint} {J : Set PhasePoint}
attribute [local irreducible] Density.move

open Passages
structure Separate (F : FlowData a T) (J : Set PhasePoint) (p Q C M A : ℝ)
    (z : PhasePoint) (y : RoughPin) : Prop where
  parent : z ∈ enlarged J p
  time : y.1 ∈ Icc (-A) T
  early : -(M*p/Q) ≤ y.1
  speed : ‖y.2.2‖ ≤ C*Q
  test : limit F C M*p < Q → cutoffV F Q < ‖y.2.2‖ ∧
    signal F J p (child F (max y.1 0) z (0,y.2.2)) z

variable {A ψ : ℝ} {y₀ : RoughPin}

theorem of_echo (h : Echo F J n ψ Q p (max y₀.1 0) z (0,y₀.2.2))
    (np : 0 < (n:ℝ)) (qp : 0 < Q) (pp : 0 < p)
    (t : y₀.1 ∈ Icc (-A) T) (l : -(M*p/Q) ≤ y₀.1)
    (b : ‖y₀.2.2‖ ≤ C*Q) (slow : Q ≤ Marks.cutoff n ψ → Q ≤ p)
    (o : Marks.wide n ψ Q ≤ p) :
    Separate F J p Q C M A z y₀ := by
  obtain ⟨_,_,w,i,_,_,_,g⟩ := h.space
  refine ⟨⟨w,i,g⟩,t,l,b,?_⟩
  intro big
  have v := (le_mul_of_one_le_left pp.le (limit_lo F C M)).trans_lt big
  have a : Marks.cutoff n ψ < Q := lt_of_not_ge (fun k => v.not_ge (slow k))
  have q : p ≤ cutoffV F Q := by
    rw [cutoffV,le_div_iff₀' (by positivity [growth_pos F.toDensity])]
    exact (mul_le_mul_of_nonneg_right
      ((le_max_left ..).trans (le_max_left ..) : 16*growth F.toDensity ≤ limit F C M) pp.le).trans big.le
  exact (to_separate h np qp o (by simpa using pp.le) a q).symm

theorem Separate.record (h : Separate F J p Q C M A z y₀)
    (cp : 1 ≤ C) (mp : 0 ≤ M) (qp : 0 < Q) (pp : 0 < p) (big : limit F C M*p < Q)
    (o : enlarged J (factor F C M*p) ⊆ K)
    (g : ∀ t ∈ Icc 0 T, ∀ x ∈ K, ‖F.toDensity.move 0 t x‖ < R) :
    reflected F.toDensity (drop (z,y₀)) ∈ visit F.toDensity K R (Initial.lag F/2)
      (widen F (factor F C M*p)) (2*growth F.toDensity*(C*Q)) := by
  have u : max y₀.1 0 ∈ Icc (0:ℝ) T := ⟨le_max_right ..,max_le h.time.2 (Initial.ends F)⟩
  obtain ⟨hs,j⟩ := compare_time F mp qp pp big h.early h.time.2
  have k : ‖((0:R3),y₀.2.2)‖ ≤ C*Q := by simpa [Prod.norm_def] using h.speed
  have f := move_signal (h.test big).2 u hs (zero_lt_one.trans_le cp) mp qp pp k j
  exact admission hs h.speed f o g

end
end CoulombR12.DatedPin
