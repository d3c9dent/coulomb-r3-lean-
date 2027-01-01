import CoulombR12.AnchorFlight.Space

/-! True acceleration primitives from the R12 bulk remainder and trace bounds. The mutual force on the anchor is retained exactly. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval ContDiff
open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open CoulombR3.Section2.Particles Section2.Sync Diagonal Orbit Coordinates PinMoment
open TreeVolume TreeVolume.Kick
open Passages (Profile)
open Passages.Angles (Calibration)
open Anchor
open Restoration (R Rp single edgeX one_cont)
variable {n m k : ℕ} {P : GroupSystem n} {B : CoulombR12.IntervalBackground}
  {w : Coordinates.Range} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right}
  {i j : Fin n} {N M Y Z C H A D L κ ξ ψ ν ρ η μ χ δ σ ε Q W S u s t : ℝ}
  {x y : Pair} {z z' : PhasePoint}
  {V I : Type} {G : SimpleGraph V}

structure Data (w : Coordinates.Range) (B : CoulombR12.IntervalBackground) (A χ : ℝ)
    (P : GroupSystem n) : Prop where
  actual : Restore.Actual B.toVlasovBackground P
  ready : Restore.Ready w B.toVlasovBackground A χ P
  beta : w.β ≤ χ
  nn : 3 ≤ (n:ℝ)

def unfixed (B : CoulombR12.IntervalBackground) (A χ : ℝ) (P : GroupSystem n) (i : Fin n) :=
  ∀ j, i ≠ j → bulkWeight P B.T A i j ≤ (n:ℝ)^χ

def light (B : CoulombR12.IntervalBackground) (A χ : ℝ) (P : GroupSystem n) (i j : Fin n) :=
  ∀ k, i ≠ k → j ≠ k → bulkWeight P B.T A i k ≤ (n:ℝ)^χ

def error (w : Coordinates.Range) (χ : ℝ) (n : ℕ) := 2*Restore.restFee w χ n 1

lemma error_nn (w : Coordinates.Range) (χ : ℝ) (p : 0 < (n:ℝ)) : 0 ≤ error w χ n := by
  unfold error Restore.restFee
  positivity [Rp χ p]

lemma Data.one (h : Data w B A χ P) : 1 ≤ (n:ℝ) := by linarith only [h.nn]

lemma Data.ordinary_bound (h : Data w B A χ P) (l : unfixed B A χ P i) :
    VelocityTest.BoundOnInterval B P i (error w χ n) := by
  intro t ht
  have p := h.actual.ph
  have g := Restore.individual h.actual h.ready (Finset.notMem_empty i)
    (fun j ne _ => l j ne) h.beta h.one ⟨le_rfl,p.nn⟩ ht
  simp only [Finset.sum_empty,sub_zero,Finset.card_empty,Nat.cast_zero] at g
  refine g.trans ?_
  unfold error Restore.restFee
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith)
    (Rp χ p.positive).le) (by norm_num)

lemma Data.rem (h : Data w B A χ P) (ne : i ≠ j) (l : light B A χ P i j)
    (hs : s ∈ Icc 0 P.t₁) (ht : t ∈ Icc 0 P.t₁) :
    ‖P.v i t - P.v i s - ∫ u in s..t, (Restore.fieldAt B.toVlasovBackground P i u +
      single P i j u)‖ ≤ error w χ n := by
  have o : Restore.untouched w B.toVlasovBackground A χ P i {j} :=
    fun k a b => l _ a (fun u => b (Finset.mem_singleton.mpr u.symm))
  have v := Restore.individual h.actual h.ready (by simpa using ne : i ∉ ({j} : Finset (Fin n)))
    o h.beta h.one hs ht
  have p := h.actual.ph
  have q := uIcc_subset_Icc hs ht
  rw [intervalIntegral.integral_add (((Restore.fc p h.actual.stop i).mono q).intervalIntegrable)
    (((one_cont p i j).mono q).intervalIntegrable), ←sub_sub]
  simpa only [error,Finset.sum_singleton,Finset.card_singleton,Nat.cast_one] using v

lemma Data.truth (h : Data w B A χ P) (e : LocalEdge P)
    (l : light B A χ P e.left e.right) (r : light B A χ P e.right e.left) :
    ApproxOnInterval B n P.t₁ (error w χ n) (recorded P e.left e.right) := by
  have ph := h.actual.ph
  have fit := h.actual.stop
  have c := particle_cont ph e.left e.right
  have nz : ∀ t ∈ Icc 0 P.t₁, 0 < ‖sep (recorded P e.left e.right t)‖ :=
    (Repeat.regular e ph.zero le_rfl).pos
  refine ⟨c,fit,nz,?_,?_⟩
  · intro u hu v hv
    rw [pair_integral (((speed_cont c).mono (uIcc_subset_Icc hu hv)).intervalIntegrable)]
    have a (i : Fin n) := P.hx_int i u (ph.zero.symm ▸ hu) v (ph.zero.symm ▸ hv)
    exact Prod.ext (a e.left) (a e.right)
  intro u hu v hv
  rw [pair_integral (((drift_contOnInterval c fit nz n).mono (uIcc_subset_Icc hu hv)).intervalIntegrable)]
  refine max_le (h.rem e.property.1.ne l hu hv) ?_
  have a := h.rem (i:=e.right) (j:=e.left) e.property.1.ne.symm r hu hv
  have b : single P e.right e.left = fun t => -single P e.left e.right t := by
    funext t
    unfold Restoration.single edgeX
    rw [←neg_sub,coulombK_neg,smul_neg]
  rw [b] at a
  exact a

end
end CoulombR12.AnchorFlight
