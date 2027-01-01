import CoulombR12.Secants.Dilation

/-! An annular observation costs at most a constant times p³, uniformly down to zero scale. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Secants
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Exceptional (dFlow blockA blockB dFlow_deriv dFlow_cont blockB_cont)
open Returns (growth)
open scoped RealInnerProductSpace Interval
variable {T a b s t r c d ε δ : ℝ} {x v w ξ η : R3} {z y : PhasePoint} {P : Density T}
attribute [local irreducible] Density.move
open Shooting
open Exceptional (global_taylor Taylor Taylor_nn dPos dPos_deriv)
open Returns
variable {α p q R : ℝ} {h : PhasePoint}

variable {K : Set PhasePoint} {C : ℝ} {A : Param} {H : Set Vars}

def event (P : Density T) (a : ℝ) (x v : R3) (d p : ℝ) : Set Vars :=
  {y | y.2 ∈ Icc 0 T ∧ d ≤ |y.2-a| ∧
    dist (pos P ((a,x),y.2) y.1) (pos P ((a,x),y.2) v) ≤ p}

lemma event_closed (P : Density T) (a : ℝ) (x v : R3) (d p : ℝ) :
    IsClosed (event P a x v d p) := by
  have t : Continuous (fun y : Vars => ((a,x),y.2)) := continuous_const.prodMk continuous_snd
  exact (isClosed_Icc.preimage continuous_snd).inter
    ((isClosed_le continuous_const (continuous_snd.sub continuous_const).abs).inter
      (isClosed_le ((pos_cont P t continuous_fst).dist
        (pos_cont P t (continuous_const (y:=v)))) continuous_const))

def band (v : R3) (α : ℝ) : Set Vars := {y | α/2 ≤ dist y.1 v ∧ dist y.1 v ≤ 2*α}

theorem in_box (P : Density T) (ha : a ∈ Icc 0 T)
    (z : ‖((x,v):PhasePoint)‖ ≤ R) (k : pre P (a,x) v ∈ K)
    (hp : 0 < α) (le : α ≤ 1) {y : Vars}
    (hy : dilate v α y ∈ event P a x v d p ∩ band v α) :
    y ∈ domain T ∧ (((a,(x,v),α),y) ∈ marked P K R d) ∧
    ‖F P ((a,(x,v),α),y)‖ ≤ p/α := by
  rcases y with ⟨ξ,b⟩
  rcases hy with ⟨⟨hb,j,h⟩,l,u⟩
  change α/2 ≤ dist (v+α • ξ) v at l
  change dist (v+α • ξ) v ≤ 2*α at u
  rw [scale_dist _ _ hp] at l u
  have i : ξ ∈ annulus := by
    refine ⟨?_,?_⟩
    · rw [mem_closedBall_zero_iff]
      exact le_of_mul_le_mul_left (by linarith) hp
    · change 1/2 ≤ ‖ξ‖
      exact le_of_mul_le_mul_left (by linarith) hp
  have b' : ((x,v):PhasePoint) ∈ closedBall 0 R := mem_closedBall_zero_iff.mpr z
  refine ⟨⟨mem_univ _,hb⟩,⟨⟨⟨ha,b',hp.le,le⟩,i,hb⟩,j,k⟩,?_⟩
  rw [scale_F _ _ _ _ _ _ hp]
  exact div_le_div_of_nonneg_right h hp.le

theorem bound (P : Density T) (ht : 0 ≤ T) (h : Two P K) (m : IsClosed K)
    (R : ℝ) (hd : 0 < d) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ C ∧
      ∀ a ∈ Icc 0 T, ∀ x v : R3, ‖((x,v):PhasePoint)‖ ≤ R → pre P (a,x) v ∈ K →
      ∀ α : ℝ, 0 < α → α ≤ ε → ∀ p : ℝ, 0 ≤ p →
      ∀ H : Set Vars, MeasurableSet H → H ⊆ event P a x v d p ∩ band v α →
        volume.real H ≤ C * p^3 := by
  obtain ⟨δ,C,b,c,g⟩ := charts P ht h m R hd
  let U := annulus ×ˢ Icc (0:ℝ) T
  let B := C + volume.real U / δ^3
  refine ⟨min δ 1,B,lt_min b one_pos,min_le_right ..,by unfold B; positivity,?_⟩
  intro a ha x v hR hk α hα hu p hp H hm sub
  let I := dilate v α ⁻¹' H
  have hv := hu.trans (min_le_right ..)
  have y (w : Vars) (hw : w ∈ I) := in_box P ha hR hk hα hv (y:=w) (sub hw)
  have est : volume.real I ≤ B*(p/α)^3 := by
    rcases le_total (p/α) δ with e|e
    · have t : C ≤ B := le_add_of_nonneg_right (by positivity)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right t (by positivity))
      apply g (a,(x,v),α) ha (p/α) (by positivity) I (hm.preimage (dilate_meas v α))
      intro w hw
      obtain ⟨s,j,k⟩ := y w hw
      exact ⟨s,j,max_le (hu.trans (min_le_left ..)) (k.trans e),k⟩
    · have u : I ⊆ U := fun w hw => (y w hw).2.1.1.2
      apply (measureReal_mono u (compact_annulus.prod isCompact_Icc).measure_lt_top.ne).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b.le e 3)
        (show 0 ≤ B by unfold B; positivity))
      unfold B
      rw [add_mul,div_mul_cancel₀ _ (by positivity)]
      exact le_add_of_nonneg_left (by positivity)
  rw [real_dilate v hα hm]
  exact (mul_le_mul_of_nonneg_left est (pow_nonneg hα.le 3)).trans_eq (by field_simp)

end
end CoulombR12.Secants
