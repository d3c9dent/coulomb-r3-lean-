import CoulombR12.ShortPaths.Words

/-! The two edge endpoints in the sampled word give exactly the signed-flow contact test on the prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ShortPaths
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Fan
open scoped Initial
variable {B : IntervalBackground} {s b N K D L R : ℝ} {J : Set ℝ} {k : ℕ}
    {X Y Z : ℝ → PhasePoint} {ι : Type} {Q : ι → ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

open PathProduct
variable {z : PathProduct.Sample k}

def pos (X : ℝ → PhasePoint) := fun t => (X t).1
def vel (X : ℝ → PhasePoint) := fun t => (X t).2

lemma before (i : Fin (k+1)) {t : ℝ} (ht : t ∈ Icc 0 B.T) :
    edge B X Y z i.castSucc t =
      (start (pos X) (ContactRules.position B) z i t,
       start (vel X) (ContactRules.velocity B) z i t) := by
  unfold edge fanWordPhase start
  rw [Fin.snoc_castSucc]
  cases i using Fin.cases with
  | zero => simp [pos,vel]
  | succ j => simp [ContactRules.position,ContactRules.velocity,B.hΨ_zero t ht]

lemma after (i : Fin (k+1)) {t : ℝ} (ht : t ∈ Icc 0 B.T) :
    edge B X Y z i.succ t =
      (finish (ContactRules.position B) z (pos Y) i t,
       finish (ContactRules.velocity B) z (vel Y) i t) := by
  unfold edge fanWordPhase finish
  cases i using Fin.lastCases with
  | last => simp [pos,vel,Fin.succ_last]
  | cast j =>
    rw [←Fin.castSucc_succ, Fin.snoc_castSucc, Fin.cons_succ]
    simp [ContactRules.position,ContactRules.velocity,B.hΨ_zero t ht]

lemma same (hs : s ≤ B.T) (i : Fin (k+1)) {r : ℝ} :
    atom B s b R r (edge B X Y z i.castSucc) (edge B X Y z i.succ) =
    ContactRules.test (Icc 0 s) false (FanDetails.C₃ B R) (b/r) r
      (start (pos X) (ContactRules.position B) z i)
      (start (vel X) (ContactRules.velocity B) z i)
      (finish (ContactRules.position B) z (pos Y) i)
      (finish (ContactRules.velocity B) z (vel Y) i) := by
  rw [ContactRules.exact_test,atom]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  have d := Icc_subset_Icc (le_refl (0:ℝ)) hs ht
  simp only [WIntegrand,before i d,after i d]

end
end CoulombR12.ShortPaths
