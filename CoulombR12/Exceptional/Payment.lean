import CoulombR12.Exceptional.LeftOver

/-! Integration over launch times before taking the supremum over targets. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

variable {D : ℝ} {l : Launch} {v : R3} {Z : ℝ → R3} {I : Set ℝ} {S : Set R3}
variable {z z' : PhasePoint} {x w : R3} {b : ℝ}
attribute [local irreducible] Density.move
variable {q₀ : Site} {J : Set ℝ}
variable {Y : Piece} {n m : ℕ} {Z₀ : Curve}
variable {F : Finset ℝ} {B : ListOf m} {q₁ : Site}

lemma time_allowance {E : Set Launch} (me : MeasurableSet E) (g : MeasurableSet J)
    (cn : 0 ≤ C) (h : ∀ a ∈ Icc 0 T, a ∉ J → fibre (velocities R) E a ≤ C) :
    (launches T R).real E ≤
      (times T).real J * (velocities R).real univ + (times T).real univ*C := by
  let H := J ×ˢ (univ : Set R3)
  have z : E ⊆ H ∪ (E \ H) := fun x h => by
    by_cases i : x ∈ H
    · exact Or.inl i
    · exact Or.inr ⟨h,i⟩
  refine ((measureReal_mono z).trans (measureReal_union_le ..)).trans ?_
  rw [launches,show H = J ×ˢ (univ : Set R3) from rfl,measureReal_prod_prod]
  refine add_le_add le_rfl (fibre_bound (me.diff (g.prod MeasurableSet.univ)) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
  by_cases i : a ∈ J
  · have x : Prod.mk a ⁻¹' (E \ H) = ∅ :=
      eq_empty_of_forall_notMem fun v b => b.2 ⟨i,trivial⟩
    unfold fibre
    rw [x,measureReal_empty]
    exact cn
  exact (measureReal_mono (preimage_mono sdiff_subset)).trans (h a ha i)

def testCost (P : Density T) (R D : ℝ) (F : Finset ℝ) (n : ℕ) :=
  2*(velocities R).real univ + (times T).real univ*sectionCost P D F n + n*Rank.charge R T

lemma testCost_nn (P : Density T) (R : ℝ) (tn : 0 ≤ T) (dn : 0 ≤ D)
    (F : Finset ℝ) (n : ℕ) : 0 ≤ testCost P R D F n :=
  add_nonneg (add_nonneg (mul_nonneg (by norm_num) measureReal_nonneg)
    (mul_nonneg measureReal_nonneg (section_nn P tn dn F n)))
    (mul_nonneg (Nat.cast_nonneg _) (Rank.charge_nn R tn))

def RankBound (P : Density T) (R D p : ℝ) : Prop :=
  ∀ (Y : Piece) (I : Set ℝ), IsClosed I → Approx P D p Y I → ∀ z,
    (launches T R).real (Rank.major P Y R p I z) ≤ Rank.charge R T * p^(0.1:ℝ)

theorem test_bound (tn : 0 ≤ T) (dn : 0 ≤ D) (pp : 0 < p) (pu : p ≤ 1) (hp : p ≤ d/2)
    (k : IsClosed K) (f : Icc 0 T ⊆ ⋃ s ∈ F, window P s) (r : RankBound P R D p)
    (u : motion P R z) (hZ : Z₀ ∈ good P D p n)
    (safe : z ∉ discarded P K R d D p (commonSites P K R d D p F)) :
    (launches T R).real (landing P K Z₀ d p z) ≤ testCost P R D F n*p^(0.000001:ℝ) := by
  obtain ⟨h,m,mn,B,y⟩ := hZ
  let U := commonSites P K R d D p F
  let E := missed P K R d D p U z
  have em : MeasurableSet E :=
    (track_meas P (level_meas P k.measurableSet _ _ _ _) z).union
      ((limited_meas P k.measurableSet R d D p
        (common_closed P tn k R d p dn F).measurableSet).preimage (Rank.site_cont P z).measurable)
  have j := section_nn P tn dn F n
  have a := time_allowance (R:=R) (left_meas P tn k R d p z Z₀ B) em
    (show 0 ≤ sectionCost P D F n * p^(0.000001:ℝ) by positivity)
    (fun a ha t => uncharged dn pp pu hp k.measurableSet f ha u h mn y t)
  have b := a.trans (add_le_add (mul_le_mul_of_nonneg_right (missed_time safe)
    measureReal_nonneg) le_rfl)
  have c : (launches T R).real (charged P R p z Z₀ B) ≤ (n:ℝ)*Rank.charge R T*p^(0.000001:ℝ) := by
    refine (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum (fun i _ => r _ _ (span_closed (B i)) (y.approx i) z)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,←mul_assoc]
    have b := Rank.charge_nn R tn
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast mn) b)
      (Rank.mono pp pu (by norm_num)) (by positivity) (by positivity)
  have sub : landing P K Z₀ d p z ⊆ leftOver P K R d p z Z₀ B ∪ charged P R p z Z₀ B := by
    intro e he
    exact or_iff_not_imp_right.mpr (fun h => ⟨he,h⟩)
  exact ((measureReal_mono sub).trans ((measureReal_union_le ..).trans
    (add_le_add b c))).trans_eq (by unfold testCost; ring)

end Exceptional
end
end CoulombR12
