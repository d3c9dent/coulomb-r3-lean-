import CoulombR12.Dependence.First
import CoulombR12.Dependence.Ball

/-! Field and gradient comparison on a common support ball. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Dependence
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
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
variable {D : C11.Datum} {Q : Density S} {y₀ w₀ : PhasePoint} {θ : ℝ → ℝ}
  {B K H U A : ℝ}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

lemma localize (Q : Density S) (le : t ≤ S) (h : ∀ s ∈ Icc 0 t, Supported (Q.f s) R) :
    CompactJet R Q.cf t Q.f ∧ CompactJet R Q.cf t Q.phaseD := by
  have a : CompactJet R Q.cf t Q.f := ⟨Q.hcf.le,(Q.shorten le).fc,(Q.shorten le).jet.bd,h⟩
  exact ⟨a,a.next (Q.shorten le).phaseDeriv (Q.shorten le).phaseC (Q.shorten le).derivBound⟩

def multiplier (R : ℝ) := max 1 (max (Jet.cap scalarK 1 R) (Jet.cap (liftK scalarK) 1 R))
lemma multiplier_pos (R : ℝ) : 0 < multiplier R := zero_lt_one.trans_le (le_max_left ..)

lemma cap {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (A : R3 →L[ℝ] X →L[ℝ] Y) (e : Jet.cap A 1 R ≤ multiplier R) (dn : 0 ≤ δ) :
    Jet.cap A δ R ≤ multiplier R * δ := by
  refine le_trans (b:=Jet.cap A 1 R * δ) (le_of_eq ?_) (mul_le_mul_of_nonneg_right e dn)
  unfold Jet.cap; ring

lemma Close.mono (h : Close P Q t ε) (i : ε ≤ δ) : Close P Q t δ :=
  ⟨fun x => (h.value x).trans i,fun x => (h.deriv x).trans i⟩

theorem compare (ht : t ∈ Icc 0 T) (i : t ∈ Icc 0 S) (a : P.c₀ ≤ R)
    (b : ∀ s ∈ Icc 0 t, Supported (Q.f s) R) (h : Near (P.f t) (Q.f t) δ) :
    Close P Q t (multiplier R * δ) := by
  obtain ⟨f,d⟩ := localize Q i.2 b
  obtain ⟨g,e⟩ := localize P ht.2 (R:=R)
    (fun s j z nz => (P.jet.supp s (Icc_subset_Icc_right ht.2 j) z nz).trans a)
  have m := right_mem_Icc.mpr ht.1
  constructor
  · intro x
    rw [field,selfField_eq,selfField_eq]
    exact (Directional.delta f g scalarK m m h.nonnegative h.value x).trans
      (cap scalarK ((le_max_left ..).trans (le_max_right ..)) h.nonnegative)
  intro x
  rw [Density.J,Density.J]
  exact (Directional.delta d e (liftK scalarK) m m h.nonnegative (h.derivative ht i) x).trans
    (cap (liftK scalarK) ((le_max_right ..).trans (le_max_right ..)) h.nonnegative)

end
end CoulombR12.Dependence
