import CoulombR12.Exceptional.Rank.Absorb

/-! Cover a projection using one time grid and one grid in the selected
parameter. Only the projected width of a nonempty cell is used. -/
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
namespace Rank
variable {M : ℝ} {Y : Piece} {j y : R3} {J : Set ℝ}

def grid (R q : ℝ) := Finset.range (⌊2*R/q⌋₊ + 1)
def cell (R q t : ℝ) : ℕ := ⌊(t+R)/q⌋₊

lemma card_grid (rn : 0 ≤ R) (qp : 0 < q) (qu : q ≤ 1) :
    ((grid R q).card : ℝ) ≤ (2*R+1)/q := by
  rw [grid,Finset.card_range]
  push_cast
  rw [add_div]
  exact add_le_add (Nat.floor_le (by positivity)) (one_le_div qp |>.mpr qu)

lemma cell_mem (a : |t| ≤ R) (qp : 0 < q) : cell R q t ∈ grid R q := by
  rw [grid,Finset.mem_range,Nat.lt_succ_iff]
  exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [le_abs_self t]) qp.le)

lemma cell_dist (a : |s| ≤ R) (b : |t| ≤ R) (qp : 0 < q) (e : cell R q s = cell R q t) :
    |t-s| ≤ q := by
  have u (t : ℝ) (h : |t| ≤ R) : cell R q t * q ≤ t+R ∧ t+R < (cell R q t + 1 : ℝ)*q :=
    ⟨(le_div_iff₀ qp).mp (Nat.floor_le (div_nonneg (by linarith [(abs_le.mp h).1]) qp.le)),
      (div_lt_iff₀ qp).mp (Nat.lt_floor_add_one _)⟩
  have i := u s a
  have j := u t b
  rw [e] at i
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma line_volume {S : Set ℝ} (qn : 0 ≤ q) (h : ∀ s ∈ S, ∀ t ∈ S, |t-s| ≤ q) :
    volume S ≠ ⊤ ∧ volume.real S ≤ 2*q := by
  rcases S.eq_empty_or_nonempty with e|⟨s,a⟩
  · rw [e,measure_empty,measureReal_empty]
    exact ⟨ENNReal.zero_ne_top,by positivity⟩
  have i : S ⊆ Icc (s-q) (s+q) := by
    intro t b
    obtain ⟨x,y⟩ := abs_le.mp (h s a t b)
    exact ⟨by linarith,by linarith⟩
  have f : volume (Icc (s-q) (s+q)) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  refine ⟨ne_top_of_le_ne_top f (measure_mono i),(measureReal_mono i f).trans ?_⟩
  rw [Real.volume_real_Icc]
  exact max_le (by linarith) (by positivity)

def lineCost (R T : ℝ) := (2*R+1)*(2*T+1)*2

theorem grid_volume (rn : 0 ≤ R) (tn : 0 ≤ T) (pp : 0 < p) (pu : p ≤ 1)
    {H : ℝ → ℝ → Prop} {U : Set ℝ}
    (hit : ∀ r ∈ U, |r| ≤ R ∧ ∃ t, |t| ≤ T ∧ H r t)
    (narrow : ∀ s t r a, H r s → H a t → |t-s| ≤ p^(0.01:ℝ) → |a-r| ≤ p^(0.44:ℝ) →
      |a-r| ≤ p^(0.555:ℝ)) :
    volume U ≠ ⊤ ∧ volume.real U ≤ lineCost R T * p^(0.105:ℝ) := by
  let x := p^(0.44:ℝ)
  let y := p^(0.01:ℝ)
  have xp : 0 < x := Real.rpow_pos_of_pos pp _
  have yp : 0 < y := Real.rpow_pos_of_pos pp _
  let F := (grid R x) ×ˢ (grid T y)
  let E (i : ℕ × ℕ) := {r | |r| ≤ R ∧ cell R x r = i.1 ∧
    ∃ t, |t| ≤ T ∧ cell T y t = i.2 ∧ H r t}
  have sub : U ⊆ ⋃ i ∈ F, E i := by
    intro r z
    obtain ⟨a,t,b,h⟩ := hit r z
    exact mem_iUnion₂.mpr ⟨(cell R x r,cell T y t),
      Finset.mem_product.mpr ⟨cell_mem a xp,cell_mem b yp⟩,a,rfl,t,b,rfl,h⟩
  have e (i : ℕ × ℕ) : volume (E i) ≠ ⊤ ∧ volume.real (E i) ≤ 2*p^(0.555:ℝ) := by
    apply line_volume (by positivity)
    rintro r ⟨a,l,s,u,g,h⟩ r' ⟨b,m,t,v,k,j⟩
    exact narrow _ _ _ _ h j (cell_dist u v yp (g.trans k.symm))
      (cell_dist a b xp (l.trans m.symm))
  have b := measure_biUnion_lt_top (μ:=volume) (f:=E) F.finite_toSet (fun i _ => (e i).1.lt_top)
  refine ⟨((measure_mono sub).trans_lt b).ne,?_⟩
  refine ((measureReal_mono sub b.ne).trans (measureReal_biUnion_finset_le F E)).trans
    ((Finset.sum_le_sum fun i _ => (e i).2).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,show F = ((grid R x) ×ˢ (grid T y)) from rfl,Finset.card_product,Nat.cast_mul]
  have a := card_grid rn xp (Real.rpow_le_one pp.le pu (by norm_num : (0:ℝ) ≤ 0.44))
  have c := card_grid tn yp (Real.rpow_le_one pp.le pu (by norm_num : (0:ℝ) ≤ 0.01))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul a c (by positivity) (by positivity))
    (by positivity)).trans_eq ?_
  unfold lineCost x y
  rw [show (0.105:ℝ)=0.555-(0.44+0.01) by norm_num,Real.rpow_sub pp,Real.rpow_add pp]
  field_simp

end Rank
end Exceptional
end
end CoulombR12
