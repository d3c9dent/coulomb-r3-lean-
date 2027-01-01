import CoulombR12.RetainedForce.Rationals

/-! Borel recognition from the measured phase alone. Membership agrees with the component for every genuine Kepler orbit. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RetainedForce
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
variable {a b T s t u H G p q Q N c C D L M β ε : ℝ} {K : KeplerSolution}

open Prescribed (Point)
open KeplerVolume (state)

/-- A single Borel test on the pin and the queried time, using the measurable
Kepler evaluation from `Prescribed.limit`. -/
def test (f : Point × ℝ → PhasePoint) (T c p q : ℝ) :=
  {x : Point × ℝ | x.2 ∈ Icc 0 T ∧ ∀ r : ℚ,
    let t := clip x.1.1 x.2 r
    c*(p+q*|t-x.1.1|) ≤ ‖(f (x.1,t)).1‖}

lemma measurable_test {f : Point × ℝ → PhasePoint} (h : Measurable f) (T c p q : ℝ) :
    MeasurableSet (test f T c p q) := by
  unfold test
  rw [ofPred_and,ofPred_forall]
  refine (measurableSet_Icc.preimage measurable_snd).inter (MeasurableSet.iInter fun r => ?_)
  have j : Measurable (fun x : Point × ℝ => clip x.1.1 x.2 r) := by unfold clip;fun_prop
  exact measurableSet_le
    (measurable_const.mul (measurable_const.add
      (measurable_const.mul (j.sub measurable_fst.fst).abs)))
    (h.comp (measurable_fst.prodMk j)).fst.norm

lemma test_iff {f : Point × ℝ → PhasePoint} (e : K.T = T)
    (g : ∀ u ∈ Icc 0 K.T, f ((s,state K s),u) = state K u) (hs : s ∈ Icc 0 K.T) :
    ((s,state K s),t) ∈ test f T c p q ↔ t ∈ keep K s c p q := by
  subst T
  constructor
  · rintro ⟨ht,r⟩
    apply rational.mpr
    intro i
    have m := uIcc_subset_Icc hs ht (mem s t (i:ℝ))
    have l := r i
    dsimp only at l
    rw [g _ m] at l
    exact ⟨m,l⟩
  intro h
  refine ⟨(kept h).1,fun r => ?_⟩
  have m := rational.mp h r
  dsimp only
  rw [g _ m.1]
  exact m.2

end
end CoulombR12.RetainedForce
