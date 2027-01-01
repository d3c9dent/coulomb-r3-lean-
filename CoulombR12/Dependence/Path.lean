import CoulombR12.Angular.Global

/-! The exact transport defect along a competing classical flow. -/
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

def field (P : Density T) (Q : Density S) (t : ℝ) (x : R3) :=
  selfField Q.f t x - selfField P.f t x

def defect (P : Density T) (Q : Density S) (t : ℝ) (z : PhasePoint) :=
  P.phaseD t z (0,field P Q t z.1)

def along (P : Density T) (Q : Density S) (t : ℝ) (z : PhasePoint) (s : ℝ) :=
  defect P Q s (Q.move t s z)

lemma partial_eq (P : Density T) (ht : t ∈ Ioo 0 T) (z w : PhasePoint) :
    P.df t z (0,w) = P.phaseD t z w := by
  have d : HasFDerivAt (fun y : PhasePoint => (t,y))
      (ContinuousLinearMap.inr ℝ ℝ PhasePoint) z :=
    (hasFDerivAt_const (𝕜:=ℝ) t z).prodMk (hasFDerivAt_id _)
  exact DFunLike.congr_fun (((P.derivative t ht z).comp z d).unique
    (P.phaseDeriv t (Ioo_subset_Icc_self ht) z)) w

lemma equation (P : Density T) (Q : Density S) (hs : s ∈ Ioo 0 T) (z : PhasePoint) :
    P.df s z (1,z.2,selfField Q.f s z.1) = defect P Q s z := by
  rw [defect,← partial_eq P hs]
  have e : ((1,z.2,selfField Q.f s z.1) : ℝ × PhasePoint) =
      (1,z.2,selfField P.f s z.1) + (0,0,field P Q s z.1) := by
    simp [field]
  rw [e,map_add,P.vlasov _ hs,zero_add]

lemma deriv (P : Density T) (Q : Density S) (le : S ≤ T) (ht : t ∈ Icc 0 S)
    (z : PhasePoint) (hs : s ∈ Ioo 0 S) :
    HasDerivAt (fun r => P.f r (Q.move t r z)) (along P Q t z s) s := by
  have m : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans_le le⟩
  have d := (Shooting.move_deriv Q ht (Ioo_subset_Icc_self hs) z).hasDerivAt
    (Icc_mem_nhds hs.1 hs.2)
  have k := (P.derivative s m (Q.move t s z)).comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk d)
  exact k.congr_deriv (equation P Q m _)

end
end CoulombR12.Dependence
