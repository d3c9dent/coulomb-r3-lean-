import CoulombR12.ContactRules.Double

/-! Index an actual product over k+1 labelled edges with k independent internal phases. Appending the last phase factors off precisely the final edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.PathProduct
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2
open scoped Interval
open ProbabilityTheory
variable {B : IntervalBackground} {C p q p' q' s t b D L R lam : ℝ}
  {X V Z U V' U' : ℝ → R3} {J : Set ℝ} {z : PhasePoint}
  {skip left right : Bool} {k n : ℕ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
open ContactRules
variable {α : Type} {F : PhasePoint → α} {A Z₀ : α} {u : Fin k → PhasePoint}

abbrev Sample (k : ℕ) := Fin k → PhasePoint
abbrev Scales (k : ℕ) := Fin (k+1) → ℝ
abbrev Flags (k : ℕ) := Fin (k+1) → Bool

def start (A : α) (F : PhasePoint → α) (x : Sample k) : Fin (k+1) → α :=
  Fin.cons A (fun i => F (x i))

def finish (F : PhasePoint → α) (x : Sample k) (Z : α) : Fin (k+1) → α :=
  Fin.snoc (fun i => F (x i)) Z

theorem before (i : Fin (k+1)) :
    start A F (Fin.snoc u z) i.castSucc = start A F u i := by
  cases i using Fin.cases with
  | zero => simp [start]
  | succ i => simp [start,Fin.castSucc_succ]

theorem after (i : Fin (k+1)) :
    finish F (Fin.snoc u z) Z₀ i.castSucc = finish F u (F z) i := by
  cases i using Fin.lastCases with
  | last => simp [finish]
  | cast i => simp [finish]

theorem penultimate : start A F (Fin.snoc u z) (Fin.last (k+1)) = F z := by
  rw [show Fin.last (k+1) = (Fin.last k).succ from rfl]
  simp [start]

theorem terminal : finish F u Z₀ (Fin.last k) = Z₀ := by simp [finish]

def product (B : IntervalBackground) (J : Set ℝ) (C : ℝ) (X V Z U : ℝ → R3)
    (p q : Scales k) (w : Flags k) (x : Sample k) : ℝ≥0∞ :=
  ∏ i : Fin (k+1), test J (w i) C (p i) (q i)
    (start X (position B) x i) (start V (velocity B) x i)
    (finish (position B) x Z i) (finish (velocity B) x U i)

theorem step (B : IntervalBackground) (J : Set ℝ) (C : ℝ) (X V Z U : ℝ → R3)
    (p q : Scales (k+1)) (w : Flags (k+1)) (x : Sample k) (z : PhasePoint) :
    product B J C X V Z U p q w (Fin.snoc x z) =
      product B J C X V (position B z) (velocity B z)
        (fun i => p i.castSucc) (fun i => q i.castSucc) (fun i => w i.castSucc) x *
      test J (w (Fin.last (k+1))) C (p (Fin.last (k+1))) (q (Fin.last (k+1)))
        (position B z) (velocity B z) Z U := by
  rw [product,Fin.prod_univ_castSucc]
  simp only [before,after,penultimate,terminal]
  rfl

end
end CoulombR12.PathProduct
