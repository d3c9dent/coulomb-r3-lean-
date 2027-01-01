import CoulombR12.FixedDetails.Drift

/-! Uniform total variation bounds for the two individual endpoint velocities of the actual interacting comparison, plus the integrated force. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.FixedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Anchor
open scoped Interval RealInnerProductSpace
variable {B : IntervalBackground} {N s t C τ a b L : ℝ} {X : ℝ → Pair} {x : Pair}
set_option synthInstance.maxSize 8192

lemma control (h : Motion B N L X) {v : ℝ → R3}
    (l : ∀ a b, ‖v b - v a‖ ≤ ‖Anchor.speed (X b) - Anchor.speed (X a)‖) :
    eVariationOn v (Icc 0 B.T) ≤ ENNReal.ofReal (2*L + 2*B.Emax*B.T) := by
  unfold eVariationOn
  refine iSup_le fun ⟨n,u,m,w⟩ => ?_
  let p := fun k => budget B X (u k)
  have step (k : ℕ) : ‖v (u (k+1)) - v (u k)‖ ≤ p (k+1) - p k :=
    (l _ _).trans (increment h (w k) (w (k+1)) (m (Nat.le_succ k)))
  refine (Finset.sum_le_sum (s:=Finset.range n)
    (g:=fun k => ENNReal.ofReal (p (k+1)-p k)) (fun k _ => ?_)).trans ?_
  · rw [edist_dist,dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (step k)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => (norm_nonneg _).trans (step k)),
    Finset.sum_range_sub]
  apply ENNReal.ofReal_le_ofReal
  dsimp [p,budget]
  linarith only [(le_abs_self _).trans (speed h (w n)),(neg_le_abs _).trans (speed h (w 0)),
    mul_le_mul_of_nonneg_left (w n).2 B.hEmax,mul_nonneg B.hEmax (w 0).1]

theorem variation (h : Motion B N L X) :
    eVariationOn (fun t => (X t).1.2) (Icc 0 B.T) ≤ ENNReal.ofReal (2*L + 2*B.Emax*B.T) ∧
    eVariationOn (fun t => (X t).2.2) (Icc 0 B.T) ≤ ENNReal.ofReal (2*L + 2*B.Emax*B.T) :=
  ⟨control h (fun u v => norm_fst_le (Anchor.speed (X v) - Anchor.speed (X u))),control h (fun u v => norm_snd_le (Anchor.speed (X v) - Anchor.speed (X u)))⟩

theorem actual (i : Init N C x) (hs : s ∈ Icc 0 B.T) :
    let Y := runOnInterval B N C s x
    let L := C+2*capOnInterval B C
    (∀ u ∈ Ioo 0 B.T, 2/(N*‖sep (Y u)‖^2) - 2*B.Emax ≤
      deriv (deriv (fun r => ‖sep (Y r)‖)) u) ∧
    (∫ u in (0:ℝ)..B.T, (N*‖sep (Y u)‖^2)⁻¹) ≤ 2*L + B.Emax*B.T ∧
    eVariationOn (fun u => (Y u).1.2) (Icc 0 B.T) ≤ ENNReal.ofReal (2*L + 2*B.Emax*B.T) ∧
    eVariationOn (fun u => (Y u).2.2) (Icc 0 B.T) ≤ ENNReal.ofReal (2*L + 2*B.Emax*B.T) := by
  have h := run i hs
  refine ⟨fun _ m => radial h m,?_,variation h⟩
  simpa only [sub_zero,pairNorm] using total h (left_mem_Icc.mpr B.hT.le)
    (right_mem_Icc.mpr B.hT.le) B.hT.le

end
end CoulombR12.FixedDetails
