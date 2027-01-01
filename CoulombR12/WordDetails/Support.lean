import CoulombR12.WordDetails.Minimum

/-! Contraction rank, actual stamp cutoff in the support mass, and the zero-remaining-gap convention. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WordDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open Repeat Sync Coordinates Passages
variable {n m J R : ℕ} {V : Type} [Fintype V] {G : SimpleGraph V}
    {B : VlasovBackground} {P Q : GroupSystem n} {N A C a b T : ℝ} {r q : ℝ → ℝ}

theorem contracted {l : ℕ} (hl : 0 < l)
    (W : ForceWalk G l) (H : StampedSubgraph G (Fin m)) (hs : H.sub = W.support)
    (hR : graphNullity W.support.coe ≤ R) :
    ∃ S : WalkContraction W H, S.TransIdx.card + 1 - S.B_vis.card + S.a ≤ R := by
  have c := (ForceWalk.support_connected hl W).coe
  unfold graphNullity at hR
  rw [card_connectedComponent_eq_one_iff.mpr c,coe_edgeSet_ncard,Nat.card_coe_set_eq] at hR
  refine walkContraction_step1 hl W H hs ?_
  rw [←edgeCount_eq_card_edgeFinset,edgeCount_eq_ncard,hs,
    ←Set.ncard_eq_toFinset_card]
  omega

theorem support (hm : 0 < m) (N ζ C : ℝ) (w : Sym2 V → ℝ)
    (wl : Sym2 V → Fin m → ℝ) (D : Exterior.Support V) :
    Exterior.supportMass hm N ζ C w wl D =
      capFactor (N^ζ) w D *
        ∑ l : (Set.toFinite D.edgeSet).toFinset → Fin m with
          stampVariation (stampedOfEdgeFun hm D l) ≤ C,
            ∏ e, wl e.val (l e) := rfl

lemma remaining (R n : ℕ) (t : ℝ) :
    walkJn R n = max 0 (n-1-R) ∧
      walkLn R n t = (t/(walkJn R n:ℝ))^(walkJn R n) ∧
      (n ≤ R+1 → walkLn R n t = 1) := by
  refine ⟨by simp [walkJn],?_,?_⟩
  · unfold walkLn
    split
    · rw [‹walkJn R n = 0›,pow_zero]
    · rfl
  · intro h
    rw [walkLn,ite_eq_left (show walkJn R n = 0 by unfold walkJn;omega)]

end
end CoulombR12.WordDetails
