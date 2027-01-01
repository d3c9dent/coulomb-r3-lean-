import CoulombR12.Exceptional.Rank.Residual

/-! Target class with at most n closed pieces. The common bound D is
allowed to be real. The two approximation errors are bounded separately. -/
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

abbrev Part := ℝ × ℝ × PhasePoint
abbrev ListOf (m : ℕ) := Fin m → Part
def spanI (i : Part) := Icc i.1 i.2.1
def part (Z : Curve) (i : Part) : Piece := (i.2.2,Z)
def omitted (F : ListOf m) := (⋃ i, spanI (F i))ᶜ

structure Covers (P : Density T) (D p : ℝ) (Z : Curve) (F : ListOf m) : Prop where
  time : (times T).real (omitted F) ≤ D*p^(0.45:ℝ)
  dates : ∀ i, 0 ≤ (F i).1 ∧ (F i).1 ≤ (F i).2.1 ∧ (F i).2.1 ≤ T
  approx : ∀ i, Approx P D p (part Z (F i)) (spanI (F i))

def good (P : Density T) (D p : ℝ) (n : ℕ) :=
  {Z ∈ curves D | ∃ m ≤ n, ∃ F : ListOf m, Covers P D p Z F}

lemma span_closed (i : Part) : IsClosed (spanI i) := isClosed_Icc

theorem good_mono (P : Density T) (dn : 0 ≤ D)
    (pn : 0 ≤ p) (pq : p ≤ q) (n : ℕ) : good P D p n ⊆ good P D q n := by
  rintro Z ⟨h,m,b,F,y⟩
  have e := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow pn pq (by norm_num : (0:ℝ) ≤ 0.45)) dn
  refine ⟨h,m,b,F,y.time.trans e,y.dates,?_⟩
  intro i
  have a := y.approx i
  exact ⟨a.bounds,fun t h => (a.near t h).trans e,fun s hs t ht =>
    (a.error s hs t ht).trans (mul_le_mul_of_nonneg_right e (abs_nonneg _))⟩

def cushion (i : Part) (p : ℝ) :=
  Icc i.1 (i.1+p) ∪ Icc (i.2.1-p) i.2.1
def enlarge (F : ListOf m) (p : ℝ) :=
  omitted F ∪ ⋃ i, cushion (F i) p

lemma enlarged_times (F : ListOf m) {s t : ℝ} (h : s ∈ omitted F)
    (e : |t-s| ≤ p) : t ∈ enlarge F p := by
  by_cases x : t ∈ omitted F
  · exact Or.inl x
  have c : t ∈ ⋃ i, spanI (F i) := not_not.mp x
  obtain ⟨i,a,b⟩ := mem_iUnion.mp c
  refine Or.inr (mem_iUnion.mpr ⟨i,?_⟩)
  have g : s ∉ Icc (F i).1 (F i).2.1 := fun hs => h (mem_iUnion.mpr ⟨i,hs⟩)
  obtain ⟨lo,hi⟩ := abs_le.mp e
  by_cases f : (F i).1 ≤ s
  · have z : (F i).2.1 < s := lt_of_not_ge fun hs => g ⟨f,hs⟩
    exact Or.inr ⟨by linarith,b⟩
  exact Or.inl ⟨a,by linarith⟩

lemma enlarge_meas (F : ListOf m) (p : ℝ) : MeasurableSet (enlarge F p) :=
  (MeasurableSet.iUnion (fun i => (span_closed (F i)).measurableSet)).compl.union
    (MeasurableSet.iUnion fun _ => measurableSet_Icc.union measurableSet_Icc)

lemma time_Icc (T a b : ℝ) (ab : a ≤ b) :
    (times T).real (Icc a b) ≤ b-a := by
  rw [times,measureReal_restrict_apply measurableSet_Icc]
  exact (measureReal_mono inter_subset_left isCompact_Icc.measure_lt_top.ne).trans_eq (by
    rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr ab)])

lemma enlarged_volume {F : ListOf m} (pp : 0 < p) (pu : p ≤ 1) (mn : m ≤ n)
    (h : (times T).real (omitted F) ≤ D*p^(0.45:ℝ)) :
    (times T).real (enlarge F p) ≤ (D+2*n)*p^(0.45:ℝ) := by
  have g := Real.rpow_le_rpow_of_exponent_ge pp pu (by norm_num : (0.45:ℝ) ≤ 1)
  rw [Real.rpow_one] at g
  have i (j : Fin m) : (times T).real (cushion (F j) p) ≤ 2*p^(0.45:ℝ) := by
    refine (measureReal_union_le _ _).trans ((add_le_add
      (time_Icc T _ _ (by linarith)) (time_Icc T _ _ (by linarith))).trans ?_)
    linarith
  refine (measureReal_union_le _ _).trans
    ((add_le_add h ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ => i j))).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  have b : (m:ℝ) ≤ n := by exact_mod_cast mn
  linarith only [mul_le_mul_of_nonneg_right b (Real.rpow_nonneg pp.le (0.45:ℝ))]

end Exceptional
end
end CoulombR12
