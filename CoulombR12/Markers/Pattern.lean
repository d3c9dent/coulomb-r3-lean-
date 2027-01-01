import CoulombR12.Markers.Rigid
import CoulombR12.Markers.Law

/-! A sufficient geometric condition for trivial symmetry of both marginal measures. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Markers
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
open Exceptional (axis axis_norm)
variable {I J : Initial} {p f g : PhasePoint → ℝ} {U : R3 ≃ᵢ R3} {i j : Fin 4}
  {π : PhasePoint → R3}
set_option synthInstance.maxSize 8192

structure Pattern (p : PhasePoint → ℝ) (R : ℝ) : Prop where
  bound : ∀ z, p z ≠ 0 → z.1 ∈ cluster R ∧ z.2 ∈ cluster R
  core : ∀ x : R3, ‖x‖ < 4*R → 0 < p (x,x)
  mark : ∀ i, ∀ x ∈ ball (center R i) R, 0 < p (x,x)

lemma Pattern.trivial (h : Pattern p R) (rp : 0 < R) (c : Continuous p)
    (d : Continuous π) (a : ∀ x, π (x,x) = x) (b : ∀ z, p z ≠ 0 → π z ∈ cluster R) :
    Trivial (Measure.map π (phaseDensity p)) := by
  intro U e
  have u (x : R3) (k : 0 < p (x,x)) : U x ∈ cluster R := by
    have g := maps c d _ (closed R) b e (x,x) k
    rwa [a] at g
  apply rigid rp
  · exact u 0 (h.core _ (by rw [norm_zero]; positivity))
  · exact u _ (h.core _ (by rw [norm_smul,Real.norm_of_nonneg (by positivity),axis_norm,mul_one]
                            linarith))
  exact fun i x hx => u x (h.mark i x hx)

theorem Pattern.asymmetric (h : Pattern p R) (rp : 0 < R) (c : Continuous p) :
    Asymmetric p :=
  ⟨h.trivial rp c continuous_fst (fun _ => rfl) (fun z k => (h.bound z k).1),
    h.trivial rp c continuous_snd (fun _ => rfl) (fun z k => (h.bound z k).2)⟩

lemma contain (rp : 0 < R) (h : x ∈ cluster R) : ‖x‖ ≤ 81*R := by
  rcases cases h with a | ⟨i,q⟩
  · linarith
  linarith [(bounds rp i).2,(band rp q).2]

theorem Pattern.supported (h : Pattern p R) (rp : 0 < R) :
    Dependence.Supported p (81*R) := by
  intro z e
  rw [Prod.norm_def]
  exact max_le (contain rp (h.bound _ e).1) (contain rp (h.bound _ e).2)

end
end CoulombR12.Markers
