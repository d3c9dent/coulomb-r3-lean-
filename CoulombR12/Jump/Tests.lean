import CoulombR12.Jump.Recovery
import CoulombR12.Jump.Magnitude

/-! Three necessary tests after the reduction. The direct case retains the restricted phase and the observation time on the admitting prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Jump
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
open Rotation
variable {σ : ℝ} {k : Fork.Leg P} {S : Set R3} {j : R3} {r₁ : SO} {U : Set (R3 × SO)} {Z : ℝ → R3}
attribute [local irreducible] Force.go
variable {F : RoughPin → Force T} {e : RoughPin} {h f b₀ : ℝ}
variable {K : Set PhasePoint} {p₀ p₁ p₂ : ℝ}

structure Rates (P : Density T) (C D h η δ p₀ p₁ p₂ : ℝ) : Prop where
  δpos : 0 < δ
  unit : δ ≤ 1
  hpos : 0 < h
  gap : h ≤ δ^3
  cn : 0 ≤ C
  dn : 0 ≤ D
  pn : 0 ≤ η
  lower : δ^6 < δ/C
  snap : entry P C h + η + D*δ^3 + η + D*δ^3 ≤ p₀
  free : dropped P C h η δ + η ≤ p₁
  big : error P C h η + η ≤ p₂

lemma Rates.width (i : Rates P C D h η δ p₀ p₁ p₂) : h ≤ δ := by
  have := i.δpos
  exact i.gap.trans (pow_le_of_le_one this.le i.unit (by norm_num))

def direct (P : Density T) (Z : ℝ → R3) (K : Set PhasePoint) (a δ p s : ℝ)
    (z : PhasePoint) :=
  P.move a 0 z ∈ K ∧ ∃ t ∈ Icc 0 s, δ ≤ |t-a| ∧ dist (P.move a t z).1 (Z t) ≤ p

def closeAt (P : Density T) (Z : ℝ → R3) (a p : ℝ) (z : PhasePoint) (e : RoughPin) :=
  dist (P.move a e.1 z).1 (Z e.1) ≤ p

def largeAt (P : Density T) (F : RoughPin → Force T) (Z : ℝ → R3)
    (a D δ p d f : ℝ) (z : PhasePoint) (e : RoughPin) :=
  δ^6 ≤ ‖kick F d f e‖ ∧ jump (kick F d f e) (P.move a e.1 z) ∈ visits P Z e.1 D p

structure Seen (P : Density T) (F : RoughPin → Force T) (Z : ℝ → R3)
    (K : Set PhasePoint) (C D h η δ a s : ℝ) (z : PhasePoint) (e : RoughPin) : Prop where
  launch : a ∈ Icc 0 s
  stop : s ≤ T
  separated : δ ≤ |a-e.1|
  pin : Admits F e C h η δ
  velocity : ‖z.2‖ ≤ D
  first : padded K (margin P C h η δ) ((reverse (F e)).go P a 0 z)
  second : padded K (margin P C h η δ) (output P F e a z 0)
  lip : Branch.Speed (fun t => (output P F e a z t).1) T D
  hit : ∃ t ∈ Icc 0 s, dist (output P F e a z t).1 (Z t) ≤ η

theorem snapshot (r : Rates P C D h η δ p₀ p₁ p₂) (w : Seen P F Z K C D h η δ a s z e)
    (l : Branch.Speed Z T D) (ht : t ∈ Icc 0 T) (u : dist (output P F e a z t).1 (Z t) ≤ η)
    (q : |t-e.1| ≤ δ^3) : closeAt P Z a p₀ z e := by
  have i := inside w.pin r.δpos
  have ha : a ∈ Icc 0 T := ⟨w.launch.1,w.launch.2.trans w.stop⟩
  obtain ⟨d,_,g⟩ := choose_sign (r.width.trans w.separated)
  have b := (transfer P w.pin r.δpos r.hpos.le r.pn r.cn ha ha g g z).1
  have k : dist (input P F e a z).1 (output P F e a z e.1).1 ≤ η := by
    rw [output,Force.go_self _ _ i,Prod.fst_add,dist_comm,dist_eq_norm,add_sub_cancel_left]
    exact w.pin.shift
  have v : dist (output P F e a z e.1).1 (output P F e a z t).1 ≤ D*δ^3 :=
    (dist_comm _ _).trans_le ((dist_eq_norm _ _).trans_le
      ((w.lip t ht _ i).trans (mul_le_mul_of_nonneg_left q r.dn)))
  have f : dist (Z t) (Z e.1) ≤ D*δ^3 := (dist_eq_norm _ _).trans_le
    ((l t ht _ i).trans (mul_le_mul_of_nonneg_left q r.dn))
  have step {x y z : R3} {a b : ℝ} (j : dist x y ≤ a) (k : dist y z ≤ b) :
      dist x z ≤ a+b := (dist_triangle ..).trans (add_le_add j k)
  exact (step (step (step (step ((dist_comm _ _).trans_le b) k) v) u) f).trans r.snap


end
end CoulombR12.Jump
