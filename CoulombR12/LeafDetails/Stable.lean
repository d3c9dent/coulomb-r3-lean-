import CoulombR12.LeafDetails.State

/-! One left record controls x, v, the corrected velocity u and the scaled difference W throughout the leaf. -/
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

variable {B : VlasovBackground} {N : ℝ} {f : Fin k → ℕ}

theorem stable (hk : 0 < k)
    (h : IsNetGroup B.E B.L0 B.C0 B.Emax b N s f X)
    (g : IsNetGroup B.E B.L0 B.C0 B.Emax b N s f Y)
    (ap : 0 < a) (x : Icc c d ⊆ X.J) (y : Icc c d ⊆ Y.J)
    (p : a^2*scaleB X.toGroupSystem c d ≤ C)
    (q : a^2*scaleB Y.toGroupSystem c d ≤ C)
    (cp : 0 ≤ C) (bp : 0 < b) (au : a ≤ 1) (cd : c ≤ d) (len : d-c ≤ a)
    (same : record X a b c = record Y a b c) :
    let H := stability k C B.L0
    ∀ t ∈ Icc c d, leafW hk X Y a t ≤ (2*H+2)*b ∧
      ∀ i, ‖X.x i t-Y.x i t‖ ≤ H*a*b ∧ ‖X.v i t-Y.v i t‖ ≤ H*b ∧
        ‖X.u i t-Y.u i t‖ ≤ (H+2)*b := by
  intro H
  have l : ∀ t x y, ‖B.E t x-B.E t y‖ ≤ X.L₀*‖x-y‖ := by rw [h.2.2.1]; exact B.hE_lip_global
  have r := close ap bp same
  have gx := h.2.2.2.2.2.2.2.2
  have gy := g.2.2.2.2.2.2.2.2
  obtain ⟨xx,vv⟩ := leaf_stability hk X Y (h.1.trans g.1.symm)
    (h.2.2.2.2.2.2.1.trans g.2.2.2.2.2.2.1.symm) B.E h.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.1 l
    ap au (by positivity : 0 ≤ 2*C) (by positivity : 0 ≤ 3*b) cd len x y
    (ordered_scale x cd p) (ordered_scale y cd q)
    (fun i t m => (gx i t (x m)).trans (by linarith))
    (fun i t m => (gy i t (y m)).trans (by linarith)) (fun i => (r i).1) (fun i => (r i).2)
  rw [h.2.2.1] at xx vv
  intro t ht
  have e (i : Fin k) : ‖X.x i t-Y.x i t‖ ≤ H*a*b :=
    (xx i t ht).trans_eq (by unfold H stability; ring)
  have v (i : Fin k) : ‖X.v i t-Y.v i t‖ ≤ H*b :=
    (vv i t ht).trans_eq (by unfold H stability; ring)
  have u (i : Fin k) : ‖X.u i t-Y.u i t‖ ≤ (H+2)*b := by
    rw [show X.u i t-Y.u i t = (X.v i t-Y.v i t) - (X.g i t-Y.g i t) by
      rw [X.hv_eq _ _ (x ht),Y.hv_eq _ _ (y ht)]
      abel]
    refine (norm_sub_le _ _).trans ?_
    linarith [v i,norm_sub_le (X.g i t) (Y.g i t),gx i t (x ht),gy i t (y ht)]
  refine ⟨leafW_le hk X Y _ _ _ (fun i => ?_),fun i => ⟨e i,v i,u i⟩⟩
  have z : ‖X.x i t-Y.x i t‖/a ≤ H*b :=
    (div_le_iff₀ ap).mpr ((e i).trans_eq (by ring))
  linarith [u i]

end
end CoulombR12.LeafDetails
