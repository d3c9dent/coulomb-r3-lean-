import CoulombR12.OriginalLabels.TrueBounds

/-! The integrated force discrepancy in p:rates, with a genuine time derivative. -/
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

open CoulombR3.Section2.Background (selfField)

/-- Integrate the difference between the particle acceleration and the
Vlasov field evaluated at that particle's own position. -/
def primitive (Q : Tower.First T) (x : State n) (i : Fin n) (t : ℝ) :=
  ∫ u in (0:ℝ)..t, (deriv (fun s => (motion x s i).2) u -
    selfField Q.f u (motion x u i).1)

/-- The supremum in (strong) is taken before squaring and averaging. -/
def labelError (Q : Tower.First T) (x : State n) (i : Fin n) :=
  bulkSupOn (fun t =>
    ‖(motion x t i).1 - (phase Q 0 t (x i)).1‖ +
    ‖(motion x t i).2 - (phase Q 0 t (x i)).2‖ + ‖primitive Q x i t‖) T

theorem acceleration (np : 0 < n) (hx : x ∈ safe 0) (i : Fin n) (t : ℝ) :
    deriv (fun s => (motion x s i).2) t = (rhs (motion x t) i).2 := by
  let L := (ContinuousLinearMap.snd ℝ R3 R3).comp (ContinuousLinearMap.proj i :
    State n →L[ℝ] PhasePoint)
  have u := CoulombR3.Section4.Main.derivative (by exact_mod_cast np) hx t
  exact (L.hasFDerivAt.comp_hasDerivAt t u).deriv

theorem primitive_eq (e : G.f = Q.f) (np : 0 < n) (hx : x ∈ safe 0)
    (i : Fin n) (ht : t ∈ Icc 0 T) :
    primitive Q x i t = Rates.residual G.extended x i t := by
  apply intervalIntegral.integral_congr_Ioo_of_le ht.1
  intro u hu
  dsimp only
  rw [acceleration np hx,forward _ hu.1.le,← e]
  exact congrArg (fun z => (rhs (run x u) i).2 - z)
    (G.e_eq ⟨hu.1.le,hu.2.le.trans ht.2⟩ (run x u i).1).symm

theorem label_eq (e : G.f = Q.f) (np : 0 < n) (hx : x ∈ safe 0)
    (hΦ : ∀ t ∈ Icc 0 T, G.extended.Φ t = phase Q 0 t) (i : Fin n) :
    labelError Q x i = Rates.error G.extended x i := by
  apply same_sup
  intro t ht
  rw [Rates.atTime,primitive_eq e np hx i ht,hΦ t ht,forward _ ht.1]

theorem strong (e : G.f = Q.f) (np : 0 < n)
    (hΦ : ∀ t ∈ Icc 0 T, G.extended.Φ t = phase Q 0 t)
    (g : Rates.OriginalControl G.extended A l ε x) :
    (∑ i, labelError Q x i ^ 2) / n ≤ (n:ℝ)^(-1+ε) := by
  simp_rw [label_eq e np g.init hΦ]
  exact g.strong

end
end CoulombR12.OriginalLabels
