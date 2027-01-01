import CoulombR12.Branch.Endpoints
import CoulombR12.Returns.Motion
import CoulombR12.Returns.Stability

/-! Outgoing hits are stable under thickening. Phase volume alone controls the resulting event. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
variable {σ : ℝ} {Z : ℝ → R3}

def speed (P : Density T) (D : ℝ) := D+1+P.M*T

theorem speed_le (P : Density T) (tn : 0 ≤ T) (D : ℝ) : D ≤ speed P D := by
  unfold speed
  linarith [mul_nonneg P.m_nonneg tn]

def visits (P : Density T) (Z : ℝ → R3) (σ D p : ℝ) :=
  {z : PhasePoint | ‖z.2‖ ≤ D ∧ ∃ t ∈ Icc 0 T, dist (P.move σ t z).1 (Z t) ≤ p}

def endpoint (P : Density T) (h : σ ∈ Icc 0 T) (g : Branch.Speed Z T D) :
    Branch.End T (speed P D) :=
  ⟨P.move σ,Z,(fun _ => P.move_preserves h),
    fun u hu t ht => (g u hu t ht).trans (mul_le_mul_of_nonneg_right
      (speed_le P (h.1.trans h.2) D) (abs_nonneg _))⟩

theorem survives (h : σ ∈ Icc 0 T) (g : Branch.Speed Z T D)
    (b : z ∈ visits P Z σ D p) (pu : p ≤ 1)
    (w : PhasePoint) (n : dist z w ≤ p) :
    w ∈ (endpoint P h g).ok ((growth P + 1)*p) := by
  have v : ‖w.2‖ ≤ D+1 := by
    have m : dist z.2 w.2 ≤ p := (le_max_right _ _).trans n
    have d := norm_sub_norm_le w.2 z.2
    rw [← dist_eq_norm,dist_comm] at d
    linarith [b.1]
  refine ⟨fun _ t => P.speed h t v,?_,?_⟩
  · intro u hu t ht
    exact (dist_eq_norm _ _).symm.trans_le (P.pos_dist h ht hu v)
  obtain ⟨t,ht,u⟩ := b.2
  have f : dist (P.move σ t w) (P.move σ t z) ≤ growth P*p :=
    ((P.move_lipschitz h ht).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left ((dist_comm w z).trans_le n) (growth_pos P).le)
  refine ⟨t,ht,?_⟩
  change ‖(P.move σ t w).1-Z t‖ ≤ _
  rw [← dist_eq_norm,add_mul,one_mul]
  exact (dist_triangle _ (P.move σ t z).1 _).trans (add_le_add ((le_max_left _ _).trans f) u)


end
end CoulombR12.Jump
