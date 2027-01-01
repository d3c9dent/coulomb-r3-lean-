import CoulombR12.OriginalLabels.Joint
import CoulombR12.TheoremA
import CoulombR12.Consequences.Joint

/-! The full convergence section on [0,T], 0 < T ≤ 1. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.OriginalLabels
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background.Picard CoulombR3.Section2.Particles
open CoulombR3.Section3.Orbit
open CoulombR3.Section4.Main (motion forward iid W₂ energyErrors variation same_sup)
open Statement
variable {T a t ε A l c C d : ℝ} {n : ℕ} {x : State n} {i j : Fin n}
    {G : FlowData a T} {Q : Tower.First T}

open CoulombR3.Section4.Main (MomentLimit PathLimit SolvesA)

/-- All three propositions of the convergence section, with one choice
of the constants and one event including both (strong) and (truebounds).
The first derivative solution is the only supplied solution. -/
theorem chapter (f₀ : PhasePoint → ℝ)
    (compact : HasCompactSupport f₀) (regular : C11.Regular f₀)
    (nonnegative : ∀ z, 0 ≤ f₀ z) (mass : (∫ z, f₀ z) = 1)
    (tp : 0 < T) (tu : T ≤ 1) (Q : Tower.First T)
    (initial : Q.f 0 = f₀) (hyp : WeightsExist f₀ Q)
    (ep : 0 < ε) (es : ε < 1/12) :
    ∃ c C d : ℝ, 0 < c ∧ 0 < C ∧ 0 < d ∧
      (∀ n : ℕ, 0 < n → ∃ H : Set (State n), MeasurableSet H ∧
        1-C*(n:ℝ)^(-d) ≤ (iid f₀ n).real H ∧ ∀ x ∈ H,
          SolvesA x ∧
          (∀ i, BoundedVariationOn (fun t => (motion x t i).2) (Icc 0 T) ∧
            total x T i ≤ C) ∧
          (∑ i, labelError Q x i ^ 2) / n ≤ (n:ℝ)^(-1+ε) ∧
          ∀ t ∈ Icc 0 T, c*(n:ℝ)^(-(1/6:ℝ)) ≤ W₂ Q.f x t ∧
            W₂ Q.f x t ≤ C*(n:ℝ)^(-(1/6:ℝ)) ∧
            energyErrors Q.f x t ≤ (n:ℝ)^(-(1/2:ℝ)+ε)) ∧
      (∀ n k : ℕ, 1 ≤ k → ∀ kn : k ≤ n,
        bulkSupOn (variation f₀ Q.f kn) T ≤
          C*(n:ℝ)^(-d) + C*Real.sqrt (k*(n:ℝ)^(-(1/2:ℝ)+ε/2))) ∧
      (∀ p : ℝ, 1 ≤ p → p < 3 → MomentLimit f₀ Q.f T p) ∧
      ∃ hc : Continuous (uncurry (coupledFlow Q)), ∀ k : ℕ, 1 ≤ k →
        PathLimit f₀ hc T k ∧ Consequences.Joint f₀ Q.f T k := by
  obtain ⟨c,C,d,cp,Cp,dp,h,tv⟩ :=
    joint_event f₀ compact regular nonnegative mass tp tu Q initial hyp ep es
  obtain ⟨hc,_,m,paths⟩ :=
    (theorem_A f₀ compact regular nonnegative mass).2 T tp.le Q initial hyp
  refine ⟨c,C,d,cp,Cp,dp,h,tv,m,hc,?_⟩
  intro k kp
  refine ⟨paths k kp,?_⟩
  let I : C11.Datum := ⟨f₀,compact,regular,nonnegative,
    CoulombR3.Section4.Main.probability_of_mass nonnegative mass⟩
  obtain ⟨P,e⟩ := C11.realize I Q initial tp.le
  have f : P.f 0 = f₀ := (congrFun e 0).trans initial
  obtain ⟨w,b,h,r⟩ := (conditions_iff regular.1.continuous Q P e).mp hyp
  have j := Consequences.fixed_joint P tp w ⟨by rwa [f],h,r⟩ k
  rwa [f,e] at j

end
end CoulombR12.OriginalLabels
