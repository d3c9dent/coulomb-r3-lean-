import CoulombR12.Exceptional.Landing

/-! Uniform bound on the uncharged velocity sections at each remaining
launch date. -/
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

def charged (P : Density T) (R p : ℝ) (z : PhasePoint) (Z : Curve) (B : ListOf m) :=
  ⋃ i, Rank.major P (part Z (B i)) R p (spanI (B i)) z
def leftOver (P : Density T) (K : Set PhasePoint) (R d p : ℝ) (z : PhasePoint) (Z : Curve)
    (B : ListOf m) := landing P K Z d p z \ charged P R p z Z B

lemma charged_meas (P : Density T) (tn : 0 ≤ T) (R p : ℝ) (z : PhasePoint)
    (Z : Curve) (B : ListOf m) : MeasurableSet (charged P R p z Z B) :=
  MeasurableSet.iUnion fun i => Rank.major_meas P tn _ _ _ (span_closed (B i)) z

lemma left_meas (P : Density T) (tn : 0 ≤ T) (k : IsClosed K) (R d p : ℝ) (z : PhasePoint)
    (Z : Curve) (B : ListOf m) : MeasurableSet (leftOver P K R d p z Z B) :=
  (landing_closed P k Z.continuous _ _ z).measurableSet.diff (charged_meas P tn R p z Z B)

lemma discount_section (dn : 0 ≤ D) (pp : 0 < p) (pu : p ≤ 1)
    (f : Icc 0 T ⊆ ⋃ s ∈ F, window P s) (ha : a ∈ Icc 0 T)
    (hu : ‖(P.move 0 a z).2‖ ≤ R) (y : Covers P D p Z₀ B) :
    (Prod.mk a ⁻¹' leftOver P K R d p z Z₀ B) ∩ ball (0:R3) R ⊆
      contacts P K (site P z a).1 Z₀ d p (omitted B) ∪
      ⋃ i, minorSet P K R d D p F (site P z a) (part Z₀ (B i)) := by
  rintro v ⟨⟨⟨t,ht,_,hit⟩,e⟩,w⟩
  by_cases b : t ∈ omitted B
  · exact Or.inl ⟨t,ht,b,hit⟩
  have m : t ∈ ⋃ i, spanI (B i) := not_not.mp b
  obtain ⟨i,hi⟩ := mem_iUnion.mp m
  have g := reduce_hit (K:=K) (d:=d) dn pp pu f ha hu (mem_ball_zero_iff.mp w).le
    ⟨ht,hi⟩ (y.approx i) hit
  exact Or.inr (mem_iUnion.mpr ⟨i,g.resolve_right (fun h => e (mem_iUnion.mpr ⟨i,h⟩))⟩)

def sectionCost (P : Density T) (D : ℝ) (F : Finset ℝ) (n : ℕ) :=
  (T+3) + ((D+2*n+2) + n*(slowCost P D+F.card))

lemma section_nn (P : Density T) (tn : 0 ≤ T) (dn : 0 ≤ D) (F : Finset ℝ) (n : ℕ) :
    0 ≤ sectionCost P D F n := by
  have := slow_nn P dn
  unfold sectionCost
  positivity

lemma uncharged (dn : 0 ≤ D) (pp : 0 < p) (pu : p ≤ 1) (hp : p ≤ d/2)
    (k : MeasurableSet K) (f : Icc 0 T ⊆ ⋃ s ∈ F, window P s) (ha : a ∈ Icc 0 T)
    (u : motion P R z) (hZ : Z₀ ∈ curves D) (mn : m ≤ n) (y : Covers P D p Z₀ B)
    (safe : a ∉ missed P K R d D p (commonSites P K R d D p F) z) :
    fibre (velocities R) (leftOver P K R d p z Z₀ B) a ≤ sectionCost P D F n * p^(0.000001:ℝ) := by
  let q := site P z a
  have tn := ha.1.trans ha.2
  have hu := (u a ha).2
  have tr := curves_trace (T:=T) dn hZ
  have e : q.1 ∈ inRange R := ⟨trivial,mem_ball_zero_iff.mpr (u a ha).1⟩
  have nh : q.1 ∉ high P K R d D p := fun h => safe (Or.inl h)
  have b := slow_nn P dn
  have t : 0 ≤ (D+2*n+2)+n*(slowCost P D+F.card) := by positivity
  by_cases h : q.1 ∈ middle P K R d D p
  · have hq : q ∉ commonSites P K R d D p F := fun c => safe (Or.inr ⟨c,h,trivial⟩)
    have j (i : Fin m) := minor_volume dn pp pu (q₁:=q) ha hu hq (y.approx i).bounds
    have w := omitted_spread tr k (l:=q.1) ha pp pu hp mn y (middle_low h)
    let S := Prod.mk a ⁻¹' leftOver P K R d p z Z₀ B
    have eq : fibre (velocities R) (leftOver P K R d p z Z₀ B) a =
        (velocities R).real (S ∩ ball (0:R3) R) := by
      unfold fibre velocities
      rw [measureReal_def,measureReal_def,Measure.restrict_apply' measurableSet_ball,
        Measure.restrict_apply' measurableSet_ball,inter_assoc,inter_self]
    rw [eq]
    refine (measureReal_mono (μ:=velocities R) (discount_section (K:=K) (d:=d) dn pp pu f ha hu y)).trans ?_
    refine (measureReal_union_le ..).trans
      ((add_le_add w ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => j i))).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,←mul_assoc]
    unfold sectionCost
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity : 0 ≤ T+3)) (Real.rpow_nonneg pp.le _))
    conv_rhs => rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (Rank.mono pp pu (by norm_num)) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ n by exact_mod_cast mn) (by positivity))
        (Rank.mono pp pu (by norm_num)) (by positivity) (by positivity))
  have low : localDensity P K R (d/2) (radius P R D p) q.1 ≤ p^(2.01:ℝ) :=
    le_of_not_ge fun r => h ⟨⟨r,e⟩,nh⟩
  refine (spread_whole (S:=Prod.mk a ⁻¹' leftOver P K R d p z Z₀ B)
    tr k (l:=q.1) ha pp pu hp (fun _ h => h.1) low).trans ?_
  exact mul_le_mul (le_add_of_nonneg_right t) (Rank.mono pp pu (by norm_num))
    (by positivity) (section_nn P tn dn F n)

end Exceptional
end
end CoulombR12
