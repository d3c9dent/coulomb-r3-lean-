import CoulombR12.Statement.Integral
import CoulombR12.Classical.Upgrade

/-! The two-time flow constructed solely from the given classical solution. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Statement
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Background Picard Returns
open scoped Interval RealInnerProductSpace
variable {T R d k r : ℝ}

/-- The characteristic used in the hypotheses is computed directly from
the given classical solution. No quantitative constants from the proof
of Theorem A occur in its type. Only launches in [0,T] will be used. -/
def phase (Q : Tower.First T) : Flow := fun s t z =>
  if hs : s ∈ Icc 0 T then (Q.jet.flow hs).atPhase z t else z

variable (Q : Tower.First T) {s t : ℝ}

theorem phase_solves (hs : s ∈ Icc 0 T) (z : PhasePoint) :
    ContinuousOn (fun t => phase Q s t z) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, phase Q s t z =
      z + ∫ r in s..t, ((phase Q s r z).2,selfField Q.f r (phase Q s r z).1) := by
  simp only [phase,dite_eq_left hs]
  exact ⟨(Q.jet.flow hs).continuousOn z,(Q.jet.flow hs).equation z⟩

theorem phase_unique (hs : s ∈ Icc 0 T) (Ψ : Flow)
    (hc : ∀ z, ContinuousOn (fun t => Ψ s t z) (Icc 0 T))
    (ho : ∀ z, ∀ t ∈ Icc 0 T, Ψ s t z =
      z + ∫ r in s..t, ((Ψ s r z).2,selfField Q.f r (Ψ s r z).1))
    (ht : t ∈ Icc 0 T) : phase Q s t = Ψ s t := by
  let U : RoughIntegralFlow 0 T s (Box.vector Q.f) := ⟨fun z t => Ψ s t z,hc,ho⟩
  funext z
  have e := U.restart (Q.jet.flow hs) hs hs (Box.kp _ _).le Q.jet.vi Q.jet.vlip z ht
  rw [U.initial hs] at e
  rw [phase,dite_eq_left hs]
  exact e

theorem phase_eq (P : Density T) (e : P.f = Q.f)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) : phase Q s t = P.move s t := by
  apply phase_unique Q hs P.move _ _ ht
  · intro z
    exact (P.move_cont continuous_const continuous_id continuous_const).continuousOn
  intro z t ht
  rw [← e]
  exact P.move_ode hs ht z

theorem integral_eq (P : Density T) (e : P.f = Q.f)
    (Γ : PhasePoint → ℝ) (R d k r : ℝ) :
    integralW T (phase Q) Γ R d k r = integralW T P.move Γ R d k r := by
  unfold integralW
  apply setIntegral_congr_fun (omega_meas T d)
  intro st h
  have a := phase_eq Q P e h.1 h.2.1
  have b := phase_eq Q P e h.1 (left_mem_Icc.mpr (h.1.1.trans h.1.2))
  simp only [a,b]

end
end CoulombR12.Statement
