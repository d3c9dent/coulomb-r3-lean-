import CoulombR12.ExteriorBounds.Loop

/-! The common width bound on the union of the two high cycle sets, with each multiplier used only on its own set. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExteriorBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior
open Centres (Side Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n}
open Centres (Model bill adj adj_nn allowance portion)

open CycleMix (Active History)

def mixed (N : ℝ) := 10*CycleMix.cost N^2
def factorAt (B : VlasovBackground) (A : Settings)
    (f : Sym2 (Fin n) → LocalEdge P) (I : Full n) :=
  scale (ringSet B A f I) (Lag.multiplier B A f)

namespace Input
variable (x : Input T D w A H Λ d M ε C)
include x

theorem cost (ext : ∀ e ∈ I.edgeSet, outer H e)
    (h : e ∈ ringSet B A (l T) I ∪ ringSet B A (rgt T) I) :
    CycleMix.pay n (Repeat.radius (l T e)) (Repeat.radius (rgt T e))
      (Icc 0 (duration P Q)) (fun t => Real.sqrt
        (factorAt B A (l T) I e t * factorAt B A (rgt T) I e t)) ≤
      ENNReal.ofReal (mixed n * Real.sqrt (sums B A (l T) P.t₁ e * sums B A (rgt T) Q.t₁ e)) := by
  obtain ⟨a,b,eq⟩ := x.agreement ext h
  unfold factorAt scale mixed
  by_cases m : e ∈ ringSet B A (l T) I
  · have ap := x.lft.active m
    rw [←T.l.size]
    by_cases k : e ∈ ringSet B A (rgt T) I
    · simp only [m,k,↓reduceIte]
      exact CycleMix.History.joint x.lft.history x.rht.history eq ap (x.rht.active k)
    simp only [m,k,↓reduceIte,mul_one]
    exact CycleMix.History.just x.lft.history x.rht.history eq ap b
  have k := (Finset.mem_union.mp h).resolve_left m
  simp only [m,k,↓reduceIte,one_mul]
  rw [←T.r.size,CycleMix.pay_swap,mul_comm (sums B A (l T) P.t₁ e),Coordinates.duration,min_comm]
  exact CycleMix.History.just x.rht.history x.lft.history eq.symm (x.rht.active k) a

theorem widthMix (ext : ∀ e ∈ I.edgeSet, outer H e)
    (p : Sym2 (Fin n) → Model (Pruning.cells B))
    (paid : ∀ e ∈ I.edgeSet, Pair.Paid T D w A C e (p e))
    (h : e ∈ ringSet B A (l T) I ∪ ringSet B A (rgt T) I) :
    (∫⁻ t in Icc 0 (duration P Q), adjusted (Model.cells p) (restrict H T.kE) e t *
       ENNReal.ofReal (Real.sqrt (factorAt B A (l T) I e t * factorAt B A (rgt T) I e t))) ≤
      ENNReal.ofReal (mixed n * Real.sqrt (sums B A (l T) P.t₁ e * sums B A (rgt T) Q.t₁ e)) := by
  have m := (Finset.mem_union.mp h).elim inside inside
  have eq := (paid e m).equal (x.agreement ext h).1
  refine le_trans (le_of_eq ?_) (x.cost ext h)
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  have r : adjusted (Model.cells p) (restrict H T.kE) e t = T.kE e t := by
    rw [adjusted,same (ext e m)]
    exact eq t
  dsimp only
  rw [r]
  change wordKernel 2 n (duration P Q) (Repeat.radius (l T e)) (Repeat.radius (rgt T e)) t * _ = _
  rw [wordKernel,indicator_of_mem ht]
  rfl

end Input

end
end CoulombR12.ExteriorBounds
