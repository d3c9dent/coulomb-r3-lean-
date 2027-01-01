import CoulombR12.MarginalExample.Mix

/-! The symmetric pair of atoms for the local quadratic velocity test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MarginalExample
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace ContDiff
open CoulombR3.Section4.Marginal (tv tv_le gaps)
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
open PairTest (Pair gap ray shift test diff)
variable {a q u : Pair} {d e : R3} {r s t c C b N : ℝ}
    {A : PhasePoint → R3} {P Q : Measure Pair} {E : Set Pair}
    {f : Pair → ℝ}

def symmetrize (P : Measure Pair) := mix (1/2) P (reflect P)

lemma half : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num

lemma swap_inv (P : Measure Pair) : symmetric (symmetrize P) := by
  rw [symmetric,symmetrize,reflected,twice,mix,mix,show (1:ℝ)-1/2=1/2 by norm_num]
  exact add_comm ..

lemma prob_half (P : Measure Pair) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (symmetrize P) := by
  have : IsProbabilityMeasure (reflect P) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  exact prob half

def H := test Prod.snd

lemma H_m : Measurable H := by
  have j := measurable_coulombK.comp PairTest.gap_cont.measurable
  have u : Measurable (diff Prod.snd) := measurable_fst.snd.sub measurable_snd.snd
  exact j.inner u

lemma half_int (l : Integrable H P) :
    Integrable H (symmetrize P) ∧ (∫ x, H x ∂symmetrize P) = ∫ x, H x ∂P := by
  have q : Integrable H (reflect P) := by
    rw [reflect,integrable_map_measure H_m.aestronglyMeasurable measurable_swap.aemeasurable]
    exact l.congr (Eventually.of_forall fun x => (PairTest.symmetric Prod.snd x).symm)
  refine ⟨(l.smul_measure ENNReal.ofReal_ne_top).add_measure
    (q.smul_measure ENNReal.ofReal_ne_top),?_⟩
  have u : (∫ x, H x ∂reflect P) = ∫ x, H x ∂P := by
    rw [reflect,integral_map measurable_swap.aemeasurable H_m.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall (PairTest.symmetric Prod.snd))
  rw [symmetrize,integrate half l q,u]
  ring

def center (e : R3) : Pair := ((0,e),0)
def point (e : R3) (r : ℝ) : Pair := shift (center e) r (ray e)
def atoms (e : R3) (r : ℝ) := symmetrize (Measure.dirac (point e r))

lemma atom (e : R3) (r : ℝ) : point e r = ((r • e,e),0) := by
  simp [point,center,shift,ray,Prod.smul_mk,Prod.mk_add_mk]

lemma atom_value (m : ‖e‖ = 1) (rp : 0 < r) : r^2 * H (point e r) = 1 := by
  have l : gap (center e) = 0 := sub_zero _
  rw [H,point,PairTest.kernel l rp,PairTest.gap_ray]
  change ⟪coulombK e,diff Prod.snd (point e r)⟫ = _
  rw [atom]
  change ⟪coulombK e,e-0⟫ = _
  rw [sub_zero,real_inner_comm,inner_coulombK_self,m,inv_one]

end
end CoulombR12.MarginalExample
