import CoulombR12.Convergence.Chapter
import CoulombR12.Statement.Coupling

/-! Equation (truebounds) on the original trajectories. -/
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

/-- The individual pair impulse in the variables of equation (A). -/
def impulse (x : State n) (T : ℝ) (i j : Fin n) :=
  (n:ℝ)⁻¹ * ∫ t in Icc 0 T, (‖(motion x t i).1 - (motion x t j).1‖ ^ 2)⁻¹

/-- The empty supremum at n=1 is taken in ℝ and hence equals zero. -/
def inverse (x : State n) (T : ℝ) (i : Fin n) :=
  sSup {r : ℝ | ∃ j, j ≠ i ∧ ∃ t ∈ Icc 0 T,
    r = ((n:ℝ) * ‖(motion x t i).1 - (motion x t j).1‖)⁻¹}

/-- The left hand side of (truebounds), measured on the same two-sided
particle trajectory as in Theorem A. -/
def total (x : State n) (T : ℝ) (i : Fin n) :=
  bulkSupOn (fun t => ‖(motion x t i).1‖ + ‖(motion x t i).2‖) T +
    (eVariationOn (fun t => (motion x t i).2) (Icc 0 T)).toReal +
    (∑ j ∈ Finset.univ.erase i, impulse x T i j) + inverse x T i

variable {B : IntervalBackground} {P : GroupSystem n}

theorem agree (h : Strong.IsOrbit B x B.T P) (ht : t ∈ Icc 0 B.T) (i : Fin n) :
    motion x t i = (P.x i t,P.v i t) := by
  rw [forward _ ht.1,Strong.realized h ht]
  rfl

theorem variation_eq (h : Strong.IsOrbit B x B.T P) (i : Fin n) :
    eVariationOn (fun t => (motion x t i).2) (Icc 0 B.T) =
      eVariationOn (P.v i) (Icc 0 B.T) :=
  eVariationOn.eq_of_eqOn fun _ ht => congrArg Prod.snd (agree h ht i)

theorem impulse_eq (h : Strong.IsOrbit B x B.T P) (i j : Fin n) :
    impulse x B.T i j = P.I_int i j (Icc 0 B.T) := by
  rw [impulse,GroupSystem.I_int,h.2.2.2.2.1]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [agree h ht i,agree h ht j]
  rfl

theorem inverse_eq (h : Strong.IsOrbit B x B.T P) (i : Fin n) :
    inverse x B.T i = bulkMaxPairInverseSep P i B.T := by
  rw [inverse,bulkMaxPairInverseSep,h.2.2.2.2.1]
  congr 1
  ext z
  simp only [mem_ofPred_eq]
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  rw [agree h ht i,agree h ht j]
  rfl

theorem total_eq (h : Strong.IsOrbit B x B.T P) (i : Fin n) :
    total x B.T i = bulkTrueBoundsLHS P B.T i := by
  have u := same_sup (T:=B.T) (g:=fun t => ‖(motion x t i).1‖ + ‖(motion x t i).2‖)
    (h:=fun t => ‖P.x i t‖ + ‖P.v i t‖) (fun t ht => by rw [agree h ht i])
  rw [total,bulkTrueBoundsLHS,bulkTotalVariation,u,variation_eq h,inverse_eq h]
  simp_rw [impulse_eq h]

theorem truebounds (g : Rates.OriginalControl B A l ε x) (i : Fin n) :
    BoundedVariationOn (fun t => (motion x t i).2) (Icc 0 B.T) ∧ total x B.T i ≤ A := by
  obtain ⟨P,h,b⟩ := g.full
  rw [BoundedVariationOn,variation_eq h i,total_eq h i]
  exact b i

end
end CoulombR12.OriginalLabels
