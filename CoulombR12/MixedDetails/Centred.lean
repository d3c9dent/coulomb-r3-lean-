import CoulombR12.MixedDetails.Interpolation
import CoulombR12.SecantDetails.Moment

/-! At the centre selected by the recent-edge criterion, split off the distant set. Keep −1/3000+8σ/3 from the less favourable Hölder term. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MixedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Repeat
open Passages Passages.Mixed
variable {N K c s u v p Q τ a b L R C I I' A B D d x y z : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}
set_option synthInstance.maxSize 8192

theorem centred (hn : 1 ≤ N) (kp : 0 ≤ K) (F : Regular s r) (G : Regular u q)
    (me : MeasurableSet J) (l : J ⊆ Icc 0 s) (m : J ⊆ Icc 0 u) (lp : 0 < L) (xy : x ≤ y)
    (a : mass N r J ≤ L*N^x) (b : mass N q J ≤ L*N^y)
    (dp : 0 ≤ d) (near : ∀ t ∈ J, |t-τ| ≤ d) :
    onSet K N r q J τ ≤ d * (K*(2*L*N^(x/3+2*y/3))) := by
  have np := zero_lt_one.trans_le hn
  have g : IntegrableOn (fun t => secantKernel K N (r t) (q t)) J := by
    refine ((SecantDetails.kernel np F G K).integrableOn_compact isCompact_Icc).mono_set ?_
    intro t ht
    exact ⟨(l ht).1, le_min (l ht).2 (m ht).2⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (part hn kp F G me l m lp xy a b) dp)
  rw [←integral_const_mul]
  refine setIntegral_mono_on (moment_int np F G l m K τ) (g.const_mul d) me ?_
  intro t ht
  exact mul_le_mul_of_nonneg_right (near t ht)
    (by unfold secantKernel; positivity [F.pos t (l ht),G.pos t (m ht)])

theorem two_regions (p : LocalTestParams) (hn : 1 ≤ N) (kp : 0 ≤ K)
    (F : Regular s r) (G : Regular u q)
    (me : MeasurableSet J) (l : J ⊆ Icc 0 s) (m : J ⊆ Icc 0 u) (lp : 0 < L)
    (a : ∀ E, MeasurableSet E → E ⊆ J → mass N r E ≤ L*N^(4*p.sigma))
    (b : ∀ E, MeasurableSet E → E ⊆ J → mass N q E ≤ L*N^(4*p.sigma))
    (near : ∀ t ∈ J, |t-τ| ≤ 2)
    (small : mass N r (J ∩ {t | N^(-(3/100:ℝ)) < |t-τ|}) ≤ L*N^(-(1/1000:ℝ))) :
    let E := {t | N^(-(3/100:ℝ)) < |t-τ|}
    onSet K N r q (J \ E) τ ≤ 2*K*L*N^(-(3/100:ℝ)+4*p.sigma) ∧
    onSet K N r q (J ∩ E) τ ≤ 4*K*L*N^(-(1/3000:ℝ)+8*p.sigma/3) ∧
    (⨅ z, onSet K N r q J z) ≤
      2*K*L*N^(-(3/100:ℝ)+4*p.sigma) + 4*K*L*N^(-(1/3000:ℝ)+8*p.sigma/3) := by
  let E := {t | N^(-(3/100:ℝ)) < |t-τ|}
  have np := zero_lt_one.trans_le hn
  have e : MeasurableSet E := measurableSet_lt measurable_const (by fun_prop)
  have f := me.diff e
  have g := me.inter e
  have d := centred hn kp F G f (sdiff_subset.trans l) (sdiff_subset.trans m) lp le_rfl
    (a _ f sdiff_subset) (b _ f sdiff_subset)
    (Real.rpow_nonneg np.le (-(3/100:ℝ))) (τ:=τ) (fun _ h => le_of_not_gt h.2)
  have h := centred hn kp F G g (inter_subset_left.trans l) (inter_subset_left.trans m) lp
    (show -(1/1000:ℝ) ≤ 4*p.sigma by linarith [p.sigma_pos])
    small (b _ g inter_subset_left) (show (0:ℝ) ≤ 2 by norm_num) (fun _ h => near _ h.1)
  rw [show 4*p.sigma/3+2*(4*p.sigma)/3 = 4*p.sigma by ring] at d
  rw [show -(1/1000:ℝ)/3+2*(4*p.sigma)/3 = -(1/3000:ℝ)+8*p.sigma/3 by ring] at h
  have d' : onSet K N r q (J \ E) τ ≤ 2*K*L*N^(-(3/100:ℝ)+4*p.sigma) :=
    d.trans_eq (by rw [Real.rpow_add np]; ring)
  have h' : onSet K N r q (J ∩ E) τ ≤ 4*K*L*N^(-(1/3000:ℝ)+8*p.sigma/3) :=
    h.trans_eq (by ring)
  refine ⟨d',h',(Mixed.centred np kp F G me l m τ).trans (le_trans ?_ (add_le_add d' h'))⟩
  unfold onSet
  rw [add_comm, integral_inter_add_sdiff e (moment_int np F G l m K τ)]

end
end CoulombR12.MixedDetails
