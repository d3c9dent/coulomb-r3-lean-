import CoulombR12.AnchorFlight.Moment
import CoulombR12.Passages.Weights

/-! The actual weight supplies the primary height. At a weak peak or outside the central interval the product stop yields an absolute distance bound. -/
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

open CoulombR3.Section2.Background

def weightCost (cal : Calibration B.toVlasovBackground) (A Z : ℝ) :=
  ((cal.Cq/cal.c)^2 + (2/B.T)*cal.K2*Z + cal.qf*cal.K3*(2+Real.log cal.Cq)^2)/A

lemma weight_nn (cal : Calibration B.toVlasovBackground) (ap : 0 < A) (zn : 0 ≤ Z) :
    0 < weightCost cal A Z := by
  unfold weightCost Calibration.qf
  positivity [B.hT,cal.cp,cal.pos2,cal.pos3,zero_lt_one.trans_le cal.cq]

lemma Peak.weight (h : Peak cal e F M δ s) (ap : 0 < A) (nn : 3 ≤ P.N)
    (bd : F.p ≤ Z) :
    bulkWeight P B.T A e.left e.right ≤
      weightCost cal A Z * Real.log P.N * F.Wscale := by
  refine (F.totalWeight_upper B.hT ap nn h.fit bd).trans_eq ?_
  have eq : F.qFactor = cal.qf := by unfold Profile.qFactor Calibration.qf;rw [h.cq]
  rw [h.c,h.cq,eq,h.k2,h.k3]
  unfold weightCost
  ring

def heavy (χ δ μ : ℝ) := (4*χ+δ+μ)/2

structure Sizes (χ δ μ : ℝ) : Prop where
  positive : 0 < χ
  tiny : χ < 1/12
  dn : 0 ≤ δ
  room : 4*χ+δ < μ

lemma Sizes.below (a : Sizes χ δ μ) : 4*χ+δ < heavy χ δ μ ∧ heavy χ δ μ < μ := by
  unfold heavy
  constructor <;> linarith only [a.room]

lemma Sizes.payment (a : Sizes χ δ μ) (cal : Calibration B.toVlasovBackground)
    (ap : 0 < A) (zn : 0 ≤ Z) :
    ∀ᶠ n : ℕ in atTop, weightCost cal A Z * Real.log n ≤ (n:ℝ)^(μ-heavy χ δ μ) := by
  exact (tendsto_natCast_atTop_atTop.eventually (eventually_log_lt_power
    (sub_pos.mpr a.below.2) (weight_nn cal ap zn))).mono fun _ h => h.le

lemma Peak.strong (h : Peak cal e F M δ s) (ap : 0 < A) (nn : 3 ≤ P.N)
    (bd : F.p ≤ Z) (pay : weightCost cal A Z * Real.log P.N ≤ P.N^(μ-heavy χ δ μ))
    (big : P.N^μ ≤ bulkWeight P B.T A e.left e.right) :
    P.N^(heavy χ δ μ) ≤ F.Wscale := by
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos P.hN (μ-heavy χ δ μ))
  rw [←Real.rpow_add P.hN,sub_add_cancel]
  exact big.trans ((h.weight ap nn bd).trans (mul_le_mul_of_nonneg_right pay F.Wscale_pos.le))

lemma identity (F : Profile P i j) (ht : t ∈ Icc 0 P.t₁) :
    F.Wscale = P.N * P.r i j t ^ 2 * (F.Dscale * Passages.height P.N F.Q (P.r i j) t) := by
  have np := P.hN
  have qp := F.hQ
  have pp := F.p_pos
  have rp := F.hsep t ht
  unfold Profile.Wscale pulseAmp Profile.Dscale Passages.height
  field_simp

lemma Peak.distant (h : Peak cal e F M δ s) (dn : 0 ≤ δ) (nn : 1 ≤ P.N)
    (ht : t ∈ Icc 0 P.t₁) (far : F.Dscale ≤ 1 ∨ F.lag ≤ |t-F.tau|) :
    F.Wscale ≤ P.N * P.r e.left e.right t ^ 2 * P.N^δ := by
  rw [identity F ht]
  apply mul_le_mul_of_nonneg_left _ (by positivity [P.hN])
  rcases far with l|l
  · exact ((mul_le_of_le_one_left (F.law.hpos ht).le l).trans
      ((F.law.maximum ht).trans l)).trans (Real.one_le_rpow nn dn)
  exact (mul_le_mul_of_nonneg_left (F.law.away ht l) F.Dscale_pos.le).trans h.product

end
end CoulombR12.AnchorFlight
