import CoulombR3.Section4.MarginalAverage
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Marginal
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Averages Energy TreeVolume
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ σ : Measure PhasePoint} {G : Background.Solution a T} {P : Background.ClassicalDensity T}
    {i j₀ : Fin n} {E F : Set (State n)} {A : Set (State k)} {α β γ θ : ℝ}

open ProbabilityTheory
variable {M N : Measure (State n)} {H : Set X}
variable {f : Fin n → State n → ℝ}

lemma restricted_sum (np : 0 < (n:ℝ)) (m : MeasurableSet E) (s : Symmetric E) (w : Covariant f)
    (me : ∀ i, AEMeasurable (f i) (samples B (Fin n))) (p : ∀ i x, 0 ≤ f i x)
    {g : State n → ℝ} (ig : IntegrableOn g E (samples B (Fin n)))
    (b : ∀ᵐ x ∂(samples B (Fin n)).restrict E, (∑ j, f j x)/n ≤ g x)
    (a : Fin k → Fin n) :
    IntegrableOn (fun x => ∑ i, f (a i) x) E (samples B (Fin n)) ∧
    (∫ x in E, ∑ i, f (a i) x ∂samples B (Fin n)) ≤ k * ∫ x in E, g x ∂samples B (Fin n) := by
  have v (i) : IntegrableOn (f i) E (samples B (Fin n)) := by
    apply (ig.integrable.mul_const (n:ℝ)).mono' (me i).restrict.aestronglyMeasurable
    filter_upwards [b] with x hx
    rw [Real.norm_of_nonneg (p i x)]
    exact (Finset.single_le_sum (f:=fun j => f j x) (fun j _ => p j x)
      (Finset.mem_univ i)).trans ((div_le_iff₀ np).mp hx)
  refine ⟨integrable_finsetSum (f:=fun i => f (a i)) _ (fun i _ => v (a i)),?_⟩
  rw [share_some np (restricted_exchange B m s) (ae_restrict_of_ae (safe_ae B n)) w v a]
  exact mul_le_mul_of_nonneg_left
    (integral_mono_ae ((integrable_finsetSum _ (fun j _ => (v j).integrable)).div_const _)
      ig b) (Nat.cast_nonneg _)

def score (B : ExtendedBackground) (i : Fin n) (x : State n) :=
  Rates.error B x i ^ 2

def selected (B : ExtendedBackground) (a : Fin k → Fin n) (x : State n) :=
  ∑ i, score B (a i) x

theorem good_scores (G : Background.Solution a T) (np : 0 < (n:ℝ)) (C c ε : ℝ)
    (a : Fin k → Fin n) :
    IntegrableOn (selected G.extended a) (event G.extended C c ε n)
      (samples G.extended (Fin n)) ∧
    (∫ x in event G.extended C c ε n, selected G.extended a x ∂samples G.extended (Fin n)) ≤
      k * scale n ε ^ 2 := by
  let B := G.extended
  let S := event B C c ε n
  have w : Covariant (score (n:=n) B) := fun e x h i =>
    congrArg (· ^ 2) (relabel_error e np h B i)
  have h := restricted_sum (B:=B) np (event_m B C c ε n) (event_symm B C c ε n) w
    (fun i => (error_meas G np i).pow_const 2) (fun _ _ => sq_nonneg _)
    (g:=fun _ => scale n ε ^ 2) (integrable_const _)
    ((ae_restrict_mem (event_m B C c ε n)).mono fun x hx =>
      (event_strong np hx).trans_eq (scale_sq np ε).symm) a
  refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))⟩
  exact int_const_le (μ:=(samples B (Fin n)).restrict S)
    (by rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter]; exact measureReal_le_one)
    (sq_nonneg _)

end
end CoulombR3.Section4.Marginal
