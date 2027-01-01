import CoulombR12.Propagation.Series

/-! Uniform phase estimate on the concatenated elapsed clock. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Propagation
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open Repeat Sync Reduction.Blocks Exterior Diagonal Repetition
variable {V : Type} [Fintype V] {J₀ : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {r : Rules V} {J : Family V} {k : Kernel V} {R : ℕ}
  {s T B Y L : ℝ}
variable {M : Sym2 V → ℝ → E →L[ℝ] E} {clock : ℝ → ℝ} {x v : E} {X W : ℝ → E}

theorem phase_bound {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}
    {C A c U N ε α ν : ℝ} {w : Sym2 V → ℝ}
    (tr : Along r J P) (q : RangeData r R)
    (env : Multi r J k s C (2*(L*A*Real.log N)) (U*N^(3*ν)) w)
    (hw : ∀ e, 0 ≤ w e) (bag : BagBound r J R N c ε α w)
    (fact : Factorials r.n R A c T C L N ε)
    (hc : 0 ≤ C) (hl : 0 < L) (hA : 0 < A) (hu : 0 ≤ U)
    (ht : s ≤ T) (hn : 2 ≤ N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hnε : 2 ≤ N^ε) (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (count : (freeCost T)^2*(1 + overhead r.n R C U T) ≤ N^ε)
    (p : PhaseEquation J s (twice k) M clock x v X W)
    (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (bounded : ∃ L' : ℝ, 0 ≤ L' ∧ ∀ e ∈ J, ∀ u ∈ Icc 0 s, twice k e u ≤ ENNReal.ofReal L') :
    ∀ t ∈ Icc 0 s, 2*(‖X t‖+‖W t‖) ≤ N^(6*ε+3*ν) := by
  have np : 1 < N := by linarith
  have n0 : 0 < N := by linarith
  let F := N^(3*ν)
  have f1 : 1 ≤ F := Real.one_le_rpow np.le (by positivity)
  have up : 0 ≤ U*F := mul_nonneg hu (zero_le_one.trans f1)
  have tn := p.pos.trans ht
  let B := freeCost T
  have bb : 1+T ≤ B := by unfold B freeCost; linarith
  have bp : 1 ≤ B := by linarith
  have b0 := zero_le_one.trans bp
  let y := fun t => 2*(‖X t‖+‖W t‖)
  have cy : ContinuousOn y (Icc 0 s) := continuousOn_const.mul (p.xc.norm.add p.wc.norm)
  obtain ⟨z,hz,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr p.pos) cy
  have yp : 0 ≤ y z := by unfold y; positivity
  have peak (t) (h : t ∈ Icc 0 s) : ‖X t‖ ≤ y z := by
    exact le_trans (show ‖X t‖ ≤ y t by unfold y; linarith [norm_nonneg (X t),norm_nonneg (W t)]) (top h)
  have mk (e) : Measurable (twice k e) := measurable_const.mul (env.1 _)
  obtain ⟨L',lp,rate⟩ := bounded
  have h := (p.words q mk hx hv ht bb yp peak lp rate).trans
    (series tr env hw bag fact hc hl hA up p.pos ht np he he1 ha b0 yp)
  have tr0 : 0 ≤ tranche B (y z) N ε := by unfold tranche; positivity
  have nn := mul_nonneg (overhead_nn r.n R C T up) tr0
  have bill := p.phase_le hx hv ht nn h z hz
  intro t ht'
  apply le_trans (show y t ≤ y z from top ht')
  apply absorb_joint hn hnε hν1 yp
  apply bill.trans
  apply le_trans _ (absorb_size bp f1 (overhead_nn r.n R C T hu) yp np he he1 count)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (overhead_scale _ _ C T hu f1) tr0) b0)

end
end CoulombR12.Propagation
