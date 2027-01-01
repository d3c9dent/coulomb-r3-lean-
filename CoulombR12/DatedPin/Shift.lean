import CoulombR12.DatedPin.Change

/-! Quantitative price of reflecting a possible negative date about zero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DatedPin
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Returns.Chart Returns.Overlap
variable {T R d p Q B c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {n : ℕ}

open CoulombR3.Section2.Background MarkPins
variable {a s t u C D M r : ℝ} {F : FlowData a T} {z e x y : PhasePoint} {J : Set PhasePoint}
attribute [local irreducible] Density.move

def factor (F : FlowData a T) (C M : ℝ) :=
  1 + growth F.toDensity * rate F.toDensity * C * M

def limit (F : FlowData a T) (C M : ℝ) :=
  max (max (16 * growth F.toDensity) (M / T)) (widen F (factor F C M))

lemma factor_lo (F : FlowData a T) (cp : 0 < C) (mp : 0 ≤ M) :
    1 ≤ factor F C M :=
  le_add_of_nonneg_right (by positivity [growth_pos F.toDensity,rate_pos F.toDensity])

lemma limit_lo (F : FlowData a T) (C M : ℝ) :
    1 ≤ limit F C M := by
  apply le_trans _ ((le_max_left ..).trans (le_max_left ..))
  linarith [growth_one F.toDensity (Initial.ends F)]

lemma compare_time (F : FlowData a T) (mp : 0 ≤ M)
    (qp : 0 < Q) (pp : 0 < p) (big : limit F C M*p < Q)
    (lt : -(M*p/Q) ≤ t) (ut : t ≤ T) :
    |t| ∈ Icc 0 T ∧ |(|t|)-max t 0| ≤ M*p/Q := by
  have tp := F.ha.trans_le F.haT
  have b : M*p/Q ≤ T := by
    rw [div_le_iff₀ qp]
    have l := (mul_le_mul_of_nonneg_right
      ((le_max_right ..).trans (le_max_left ..) : M/T ≤ limit F C M) pp.le).trans big.le
    rwa [div_mul_eq_mul_div,div_le_iff₀ tp,mul_comm Q] at l
  rcases le_total t 0 with g|g
  · rw [abs_of_nonpos g,max_eq_right g,sub_zero,abs_neg,abs_of_nonpos g]
    exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
  rw [abs_of_nonneg g,max_eq_left g,sub_self,abs_zero]
  exact ⟨⟨g,ut⟩,by positivity⟩

lemma move_signal (h : signal F J p (child F u z e) z)
    (hu : u ∈ Icc 0 T) (hs : s ∈ Icc 0 T)
    (cp : 0 < C) (mp : 0 ≤ M) (qp : 0 < Q) (pp : 0 < p)
    (b : ‖e‖ ≤ C*Q) (a₁ : |s-u| ≤ M*p/Q) :
    signal F J (factor F C M*p) (child F s z e) z := by
  have g := growth_pos F.toDensity
  have r := rate_pos F.toDensity
  obtain ⟨x,y,⟨i,j,b₁,h₁,b₂,h₂,l,v,w⟩,k,m⟩ := h
  have pp' := le_mul_of_one_le_left pp.le (factor_lo F cp mp)
  refine ⟨x,y,⟨i,j,b₁,h₁,b₂,h₂,l,v.trans pp',w.trans pp'⟩,?_,m.trans pp'⟩
  apply (dist_triangle _ (child F u z e) _).trans
  apply (add_le_add (child_change F hu hs z e) k).trans
  calc
    _ ≤ growth F.toDensity * (rate F.toDensity * (C*Q) * (M*p/Q)) + p := by gcongr
    _ = _ := by unfold factor; field_simp; ring

end
end CoulombR12.DatedPin
