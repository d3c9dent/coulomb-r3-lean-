import CoulombR12.Isometries.Rotation
import CoulombR12.Warm.Smooth

/-! A smooth initial density obtained by reversing a classical trajectory. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Isometries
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
variable {U V : R3 ≃ₗᵢ[ℝ] R3} {I : Initial} {p : PhasePoint → ℝ}
set_option synthInstance.maxSize 8192

def asFirst (P : Density T) : Tower.First T :=
  ⟨P.f,P.fc,P.df,P.derivative,P.vlasov,P.phaseD,P.phaseDeriv,P.phaseC,⟨P.c₀,P.jet.supp⟩⟩

lemma phase_smooth (P : Density T) (tp : 0 < T) (hp : P.f 0 = I.p) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (P.f t) := by
  obtain ⟨Q,h⟩ := Tower.upgrade I (asFirst P) tp hp
  have e : Q.f = P.f := h
  rw [← e]
  exact Tower.phase_smooth Q (by rw [e,hp]; exact ⟨I.compact,I.smooth⟩) t ht

def backward (I : Initial) (P : Density T) (tp : 0 < T) (hp : P.f 0 = I.p) : Initial where
  p := P.f T ∘ flip
  compact := by
    apply HasCompactSupport.comp_homeomorph (φ:=flip.toHomeomorph)
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:PhasePoint) P.c₀)
    exact fun z h => mem_closedBall_zero_iff.mpr (P.jet.supp T (right_mem_Icc.mpr tp.le) z h)
  smooth := (phase_smooth P tp hp (right_mem_Icc.mpr tp.le)).comp flip.contDiff
  nn := fun z => P.nonneg T (right_mem_Icc.mpr tp.le) (flip z)
  prob := by
    apply CoulombR3.Section4.Main.probability_of_mass
      (fun z => P.nonneg T (right_mem_Icc.mpr tp.le) (flip z))
    exact (law (LinearIsometryEquiv.refl ℝ R3) (LinearIsometryEquiv.neg ℝ)
      (P.f T)).trans (Window.mass_one P (right_mem_Icc.mpr tp.le))

theorem agrees (P : Density T) (tp : 0 < T) (hp : P.f 0 = I.p)
    {Q : Density S} (le : T ≤ S) (hq : Q.f 0 = (backward I P tp hp).p) (ht : t ∈ Icc 0 T) :
    Q.f t = P.f (T-t) ∘ flip := by
  have e : (Q.shorten le).f 0 = ((rev T).first P).f 0 := by
    change Q.f 0 = P.f (T-0) ∘ flip
    rw [sub_zero]
    exact hq
  exact C11.compare_first (Q.shorten le) ((rev T).first P) e t ht

end
end CoulombR12.Isometries
