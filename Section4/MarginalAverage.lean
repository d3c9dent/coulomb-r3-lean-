import CoulombR3.Section4.MarginalError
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

lemma Symmetric.compl (s : Symmetric E) : Symmetric Eᶜ :=
  fun e x hx h => hx ((s.iff e x).mp h)

lemma restricted_exchange (B : ExtendedBackground) (m : MeasurableSet E) (s : Symmetric E) :
    Exchangeable ((samples B (Fin n)).restrict E) := by
  intro e
  have a := (samples_preserve B e).restrict_preimage m
  rw [show relabel e ⁻¹' E = E by ext;exact s.iff _ _] at a
  exact a

def Covariant (f : Fin n → State n → ℝ) :=
  ∀ (e : Perm n) (x : State n), x ∈ safe 0 → ∀ i, f i (relabel e x) = f (e i) x

lemma same_mean (s : Exchangeable M) (h : ∀ᵐ x ∂M, x ∈ safe 0)
    (w : Covariant f) (v : ∀ i, Integrable (f i) M) (i j : Fin n) :
    (∫ x, f i x ∂M) = ∫ x, f j x ∂M := by
  let e := Equiv.swap i j
  have a := s e
  have d : AEStronglyMeasurable (f i) (M.map (relabel e)) := by
    rw [a.map_eq];exact (v i).aestronglyMeasurable
  have b := integral_map a.measurable.aemeasurable d
  rw [a.map_eq] at b
  refine b.trans (integral_congr_ae (h.mono fun x hx => ?_))
  dsimp only
  rw [w e x hx i,show e i = j from Equiv.swap_apply_left ..]

lemma share (np : 0 < (n:ℝ)) (s : Exchangeable M) (h : ∀ᵐ x ∂M, x ∈ safe 0)
    (w : Covariant f) (v : ∀ i, Integrable (f i) M) (i : Fin n) :
    (∫ x, f i x ∂M) = ∫ x, (∑ j, f j x) / n ∂M := by
  rw [integral_div,integral_finsetSum _ (fun j _ => v j)]
  rw [Finset.sum_congr rfl (fun j _ => same_mean s h w v j i),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ np.ne']

lemma share_some (np : 0 < (n:ℝ)) (s : Exchangeable M) (h : ∀ᵐ x ∂M, x ∈ safe 0)
    (w : Covariant f) (v : ∀ i, Integrable (f i) M) (g : Fin k → Fin n) :
    (∫ x, ∑ i, f (g i) x ∂M) = k * ∫ x, (∑ j, f j x) / n ∂M := by
  rw [integral_finsetSum (f:=fun i => f (g i)) _ (fun i _ => v (g i))]
  rw [Finset.sum_congr rfl (fun i _ => share np s h w v (g i)),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end CoulombR3.Section4.Marginal
