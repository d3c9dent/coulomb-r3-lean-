import CoulombR12.Secants.Extension

/-! Independent velocity and time columns of the divided difference, including scale zero. -/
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

lemma sec_time (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (z : PhasePoint) (ξ : R3) (α : ℝ) :
    HasDerivWithinAt (fun t => (sec P a t z (0,ξ) α).1)
      (sec P a b z (0,ξ) α).2 (Icc 0 T) b := by
  by_cases e : α = 0
  · simp only [e,sec_zero]
    exact B_deriv P ha hb z ξ
  simp only [sec_ne _ _ _ _ _ e,Prod.smul_fst,Prod.fst_sub,Prod.smul_snd,Prod.snd_sub]
  have h (y : PhasePoint) : HasDerivWithinAt (fun t => (P.move a t y).1)
      (P.move a b y).2 (Icc 0 T) b := (move_deriv P ha hb y).fst
  exact ((h (z+α • ((0,ξ):PhasePoint))).sub (h z)).const_smul α⁻¹

lemma sec_space (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (z : PhasePoint) (ξ : R3) (α : ℝ) :
    HasFDerivAt (fun w => (sec P a b z (0,w) α).1)
      (blockB P a b (z+α • ((0,ξ):PhasePoint))) ξ := by
  by_cases e : α = 0
  · simp only [e,sec_zero,zero_smul,add_zero]
    exact (blockB P a b z).hasFDerivAt
  let U := ContinuousLinearMap.inr ℝ R3 R3
  have hp := (dPos_deriv P ha hb (z+α • U ξ)).comp ξ
    ((U.hasFDerivAt.const_smul α).const_add z)
  have k := (hp.sub_const (P.move a b z).1).const_smul α⁻¹
  simp only [sec_ne _ _ _ _ _ e,Prod.smul_fst,Prod.fst_sub]
  have l : α⁻¹ • ((dPos P a b (z+α • U ξ)).comp (α • U)) =
      blockB P a b (z+α • U ξ) := by
    apply ContinuousLinearMap.ext
    intro w
    change α⁻¹ • dPos P a b (z+α • U ξ) (α • U w) = dPos P a b (z+α • U ξ) (U w)
    rw [map_smul,inv_smul_smul₀ e]
  rw [l] at k
  exact k

abbrev Param := ℝ × PhasePoint × ℝ
abbrev Vars := R3 × ℝ
abbrev Point := Param × Vars

def F (P : Density T) (q : Point) :=
  (sec P q.1.1 q.2.2 q.1.2.1 (0,q.2.1) q.1.2.2).1

def slope (P : Density T) (q : Point) :=
  blockB P q.1.1 q.2.2 (q.1.2.1+q.1.2.2 • ((0,q.2.1):PhasePoint))

def J (P : Density T) (q : Point) :=
  column (slope P q) (sec P q.1.1 q.2.2 q.1.2.1 (0,q.2.1) q.1.2.2).2

theorem csec (P : Density T) (ht : 0 ≤ T) :
    Continuous (fun q : Point => sec P q.1.1 q.2.2 q.1.2.1 (0,q.2.1) q.1.2.2) :=
  sec_cont P ht continuous_fst.fst continuous_snd.snd continuous_fst.snd.fst
    (continuous_const.prodMk continuous_snd.fst) continuous_fst.snd.snd

lemma cont_F (P : Density T) (ht : 0 ≤ T) : Continuous (F P) := (csec P ht).fst

lemma cont_slope (P : Density T) (ht : 0 ≤ T) : Continuous (slope P) := by
  apply continuous_clm_apply.mpr
  intro w
  exact blockB_cont P ht continuous_fst.fst continuous_snd.snd
    (continuous_fst.snd.fst.add (continuous_fst.snd.snd.smul
      ((continuous_const (y:=(0:R3))).prodMk continuous_snd.fst))) continuous_const

lemma cont_J (P : Density T) (ht : 0 ≤ T) : Continuous (J P) := by
  apply continuous_clm_apply.mpr
  intro w
  exact ((cont_slope P ht).clm_apply (continuous_const (y:=w.1))).add
    ((continuous_const (y:=w.2)).smul (csec P ht).snd)

def parameters (T : ℝ) : Set Param := {q | q.1 ∈ Icc 0 T}
def domain (T : ℝ) : Set Vars := univ ×ˢ Icc 0 T

theorem derivative (P : Density T) (a : Param) (ha : a ∈ parameters T)
    (y : Vars) (hy : y ∈ domain T) :
    HasFDerivWithinAt (fun w => F P (a,w)) (J P (a,y)) (domain T) y := by
  change a.1 ∈ Icc 0 T at ha
  exact Slices.joint (F:=fun w => F P (a,w)) (J:=fun w => slope P (a,w))
    (fun x t ht => sec_space P ha ht a.2.1 x a.2.2)
    ((cont_slope P (ha.1.trans ha.2)).comp (continuous_const.prodMk continuous_id))
    (sec_time P ha hy.2 a.2.1 y.1 a.2.2)

end
end CoulombR12.Secants
