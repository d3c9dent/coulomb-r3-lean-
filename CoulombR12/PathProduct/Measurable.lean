import CoulombR12.PathProduct.Edges

/-! Joint measurability of all edge tests under the actual product measure, including the choices that omit a unit-scale velocity test. -/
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

variable {E : Type} [MeasurableSpace E]

theorem test_meas {x v y w : E → ℝ → R3}
    (a : Measurable (uncurry x)) (b : Measurable (uncurry v))
    (c : Measurable (uncurry y)) (d : Measurable (uncurry w)) :
    Measurable (fun z => test J skip C p q (x z) (v z) (y z) (w z)) := by
  have h : Measurable (fun z : E × ℝ =>
      integrand skip C p q (x z.1) (v z.1) (y z.1) (w z.1) z.2) := by
    have e : MeasurableSet {z : E × ℝ | skip = true ∧ q = 1} := by
      by_cases t : skip = true ∧ q = 1
      · simp [t.1,t.2]
      · simp only [t,ofPred_false,MeasurableSet.empty]
    have y' : MeasurableSet {z : E × ℝ | ‖x z.1 z.2 - y z.1 z.2‖ ≤ C*p ∧
        ((skip = true ∧ q = 1) ∨ ‖v z.1 z.2 - w z.1 z.2‖ ≤ C*q)} :=
      (measurableSet_le (a.sub c).norm measurable_const).inter
        (e.union (measurableSet_le (b.sub d).norm measurable_const))
    exact measurable_const.ite y' measurable_const
  exact h.lintegral_prod_right'

theorem start_m {Y : PhasePoint → ℝ → R3} (a : Measurable X) (b : Measurable (uncurry Y))
    (i : Fin (k+1)) : Measurable (fun z : Sample k × ℝ => start X Y z.1 i z.2) := by
  cases i using Fin.cases with
  | zero => simpa only [start,Fin.cons_zero] using
      (show Measurable (fun z : Sample k × ℝ => X z.2) from a.comp measurable_snd)
  | succ i =>
    simp only [start,Fin.cons_succ]
    have t : Measurable (fun z : Sample k × ℝ => (z.1 i,z.2)) := by fun_prop
    exact b.comp t

theorem finish_m {Y : PhasePoint → ℝ → R3} (a : Measurable X) (b : Measurable (uncurry Y))
    (i : Fin (k+1)) : Measurable (fun z : Sample k × ℝ => finish Y z.1 X i z.2) := by
  cases i using Fin.lastCases with
  | last =>
    simp only [finish,Fin.snoc_last]
    exact a.comp measurable_snd
  | cast i =>
    simp only [finish,Fin.snoc_castSucc]
    have t : Measurable (fun z : Sample k × ℝ => (z.1 i,z.2)) := by fun_prop
    exact b.comp t

theorem position_m (B : IntervalBackground) : Measurable (uncurry (position B)) :=
  measurable_fst.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))

theorem velocity_m (B : IntervalBackground) : Measurable (uncurry (velocity B)) :=
  measurable_snd.comp (B.hΨ0_joint_meas.comp (measurable_snd.prodMk measurable_fst))

theorem product_m (hx : Measurable X) (hv : Measurable V)
    (hz : Measurable Z) (hu : Measurable U) (p q : Scales k) (w : Flags k) :
    Measurable (product B J C X V Z U p q w) := by
  unfold product
  exact Finset.measurable_prod _ (fun i _ =>
    test_meas (x:=fun t => start X (position B) t i) (v:=fun t => start V (velocity B) t i)
      (y:=fun t => finish (position B) t Z i) (w:=fun t => finish (velocity B) t U i)
      (start_m hx (position_m B) i) (start_m hv (velocity_m B) i)
      (finish_m hz (position_m B) i) (finish_m hu (velocity_m B) i))

end
end CoulombR12.PathProduct
