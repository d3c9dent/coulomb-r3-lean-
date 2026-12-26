import CoulombR3.Section4.RatesSingle
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section4.Rates
open Section1 Section2 Section2.Sync Section2.Particles Section3
open Section3.Diagonal Section3.Orbit Section3.Coordinates
open Section3.FirstEquality Section3.Specification Section3.Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {n i j g k b K M₀ r₀ : ℕ} {a T A B₀ b₀ D Z ε η θ d δ δ' ν α β γ c C lam τ : ℝ}
    {B : ExtendedBackground} {U : Pins.Calibration} {r : Coordinates.Range}
    {P : GroupSystem n} {y : State n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  firstRank Sync.size

open SimpleGraph Stop
variable {f : Sym2 (Fin n) → LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {v : Sym2 (Fin n) → ℝ} {u : Fin n → Fin n → ℝ}
    {M L N : ℝ} {m : ℕ} {w : Sym2 (Fin n) → Fin m → ℝ}

variable {t s : ℝ} {i₀ j₀ : Fin n}


def residual (B : ExtendedBackground) (y : State n) (i : Fin n) (t : ℝ) :=
  ∫ u in (0:ℝ)..t, ((rhs (run y u) i).2 - B.E u (run y u i).1)

def atTime (B : ExtendedBackground) (y : State n) (i : Fin n) (t : ℝ) :=
  ‖(run y t i).1 - (B.Φ t (y i)).1‖ +
  ‖(run y t i).2 - (B.Φ t (y i)).2‖ + ‖residual B y i t‖

def error (B : ExtendedBackground) (y : State n) (i : Fin n) :=
  bulkSupOn (atTime B y i) B.T

def gronwall (B : ExtendedBackground) :=
  (3+B.L0)*(1+B.L0*Real.exp B.L0)

lemma gronwall_pos (B : ExtendedBackground) : 0 < gronwall B := by
  have := B.hL0
  unfold gronwall
  positivity

lemma atTime_nn (B : ExtendedBackground) (y : State n) (i : Fin n) (t : ℝ) :
    0 ≤ atTime B y i t := by unfold atTime;positivity

lemma realized (h : IsOrbit B y B.T P) {t : ℝ} (ht : t ∈ Icc 0 B.T) :
    run y t = history P t := by
  have H : Physical P := ⟨h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.1⟩
  rw [H.realized (by rwa [h.finish]),h.input]

lemma residual_eq (h : IsOrbit B y B.T P) (i : Fin n) (ht : t ∈ Icc 0 B.T) :
    residual B y i t = bulkRemainderIntegral B.toVlasovBackground P i ∅ t := by
  apply intervalIntegral.integral_congr_Ioo_of_le ht.1
  intro u hu
  dsimp only
  rw [realized h ⟨hu.1.le,hu.2.le.trans ht.2⟩]
  unfold bulkRemainderIntegrand
  congr 1
  simp only [bulkPairForce,h.2.2.2.2.1,←Finset.smul_sum]
  change (n:ℝ)⁻¹ • ∑ j, coulombK (P.x i u - P.x j u) = _
  congr 1
  symm
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro j _ hj
  have e : j = i := by simpa using hj
  subst j
  simp [coulombK]

lemma residual_eq_integral (np : 0 < (n:ℝ)) (hy : y ∈ safe 0)
    (B : ExtendedBackground) (i : Fin n) (ht : 0 ≤ t) :
    residual B y i t = ∫ u in (0:ℝ)..t, (deriv (fun v => (run y v i).2) u -
      B.E u (run y u i).1) := by
  apply intervalIntegral.integral_congr_Ioo_of_le ht
  intro u hu
  have d := ((run_spec np hy).2.2.2 u hu.1.le).1.hasDerivAt (Ici_mem_nhds hu.1)
  let L := (ContinuousLinearMap.snd ℝ R3 R3).comp (ContinuousLinearMap.proj i :
    State n →L[ℝ] PhasePoint)
  exact congrArg (fun z => z - B.E u (run y u i).1) (L.hasFDerivAt.comp_hasDerivAt u d).deriv.symm

end
end CoulombR3.Section4.Rates
