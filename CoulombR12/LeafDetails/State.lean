import CoulombR12.LeafDetails.Differential

/-! Record both states with the precise position and velocity meshes a b and b, without a subgrid factor. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.LeafDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}
open PolyDetails
variable {i : Fin k} {g : ℝ}

def record (X : TestGroup k) (a b t : ℝ) : StateToken k :=
  (posGrid (a*b) (fun i => X.x i t),velGrid b (fun i => X.u i t))

theorem close (ap : 0 < a) (bp : 0 < b) (same : record X a b t = record Y a b t) :
    ∀ i, ‖X.x i t-Y.x i t‖ ≤ a*(3*b) ∧ ‖X.u i t-Y.u i t‖ ≤ 3*b := by
  intro i
  have hx := norm_sub_le_of_posGrid_eq (mul_pos ap bp)
    (x:=fun i => X.x i t) (y:=fun i => Y.x i t) (congrArg Prod.fst same) i
  have hu := norm_sub_le_of_velGrid_eq bp
    (u:=fun i => X.u i t) (v:=fun i => Y.u i t) (congrArg Prod.snd same) i
  exact ⟨hx.trans_eq (by ring),hu⟩

def stability (k : ℕ) (C L : ℝ) := 3 * leafStabilityConst k (2*C) L

theorem stability_pos (k : ℕ) (C L : ℝ) : 0 < stability k C L :=
  mul_pos (by norm_num) (leafStabilityConst_pos _ _ _)

theorem ordered_scale (x : Icc c d ⊆ P.J) (cd : c ≤ d) (sc : a^2*scaleB P c d ≤ C) :
    a^2*intervalB P c d ≤ 2*C := by
  have u : intervalB P c d ≤ 2*scaleB P c d := by
    linarith [(scale_eq x cd).1,P.hL₀]
  linarith [mul_le_mul_of_nonneg_left u (sq_nonneg a)]

end
end CoulombR12.LeafDetails
