import CoulombR12.Convergence.Weighted
import CoulombR12.Graph.Bulk

/-! Identification with the original Coulomb dynamics. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.FirstEquality
namespace CoulombR12.Strong
open Rates
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {n i j g k b K M₀ r₀ : ℕ} {a T A B₀ b₀ D Z ε η θ d δ δ' ν α β γ c C lam τ : ℝ}
    {B : IntervalBackground} {U : Pins.Calibration} {r : Coordinates.Range}
    {P : GroupSystem n} {y : State n}
variable {t s : ℝ} {i₀ j₀ : Fin n} {M L N : ℝ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {u : Passages.Graph.Settings} {Λ : Finset ℝ}

def IsOrbit (B : IntervalBackground) (y : State n) (s : ℝ) (P : GroupSystem n) :=
  IsPhysicalSystem B.toVlasovBackground (trial B n) y s P

namespace IsOrbit
variable (h : IsOrbit B y s P)
include h
lemma finish : P.t₁ = s := h.2.2.2.1
lemma input : history P 0 = y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,e,f⟩ := h
  exact funext fun i => Prod.ext (e i) (f i)
lemma physical : Physical P := by
  obtain ⟨_,_,z,_,u,_,o,g,b,_,v,_⟩ := h
  exact ⟨z,u,o,g,b,v⟩
end IsOrbit

def gronwall (B : IntervalBackground) :=
  (3+B.L0)*(1+B.L0*Real.exp B.L0)

lemma gronwall_pos (B : IntervalBackground) : 0 < gronwall B := by
  have := B.hL0
  unfold gronwall
  positivity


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
    (B : IntervalBackground) (i : Fin n) (ht : 0 ≤ t) :
    residual B y i t = ∫ u in (0:ℝ)..t, (deriv (fun v => (run y v i).2) u -
      B.E u (run y u i).1) := by
  apply intervalIntegral.integral_congr_Ioo_of_le ht
  intro u hu
  have d := ((run_spec np hy).2.2.2 u hu.1.le).1.hasDerivAt (Ici_mem_nhds hu.1)
  let L := (ContinuousLinearMap.snd ℝ R3 R3).comp (ContinuousLinearMap.proj i :
    State n →L[ℝ] PhasePoint)
  exact congrArg (fun z => z - B.E u (run y u i).1) (L.hasFDerivAt.comp_hasDerivAt u d).deriv.symm

end
end CoulombR12.Strong
