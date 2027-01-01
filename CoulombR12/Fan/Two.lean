import CoulombR12.Fan.Edges
import CoulombR12.Fan.Thin
import CoulombR12.Fan.Payment

/-! Only the first two hits of the word require an improved cost. The outer trajectories can be deterministic, conditioned on a previous choice of the other labels. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

open Initial (ud ud_pos)

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {V W : Set Ω} {i j : ℝ}

lemma separately (r : μ.real W ≤ i)
    (h : ∀ E ⊆ V, (∀ x ∈ E, x ∉ W) → μ.real E ≤ j) : μ.real V ≤ i+j := by
  have l : V ⊆ W ∪ (V \ W) := by
    intro x hx
    by_cases g : x ∈ W
    · exact Or.inl g
    exact Or.inr ⟨hx,g⟩
  exact ((measureReal_mono l).trans (measureReal_union_le ..)).trans
    (add_le_add r (h _ sdiff_subset (fun _ m => m.2)))
end

def dual (B : IntervalBackground) (s p : ℝ) (X Z : ℝ → PhasePoint) (y : PhasePoint)
    (Q : ℝ → Prop) :=
  ∃ t ∈ Icc 0 s, ∃ u ∈ Icc 0 s, Q |u-t| ∧ aim X B p y t ∧ aim Z B p y u

structure Budget (F : FlowData a T) (R d : ℝ) (n : ℕ) : Prop extends Prices F.extended R n where
  bound : F.extended.C0 + F.extended.Emax ≤ R
  horizon : d ≤ 1
  mend : medium n ≤ d
  localBound : 2*d ≤ Local.localTime F.extended.L0

namespace Budget
variable (g : Budget F R d n)
include g

lemma rn : 0 ≤ R := by linarith [g.bound,F.extended.hC0,F.extended.hEmax]

theorem fast_two (hs : s ∈ Icc 0 T) (hx : Track s (scale n) R X) (hz : Track s (scale n) R Z)
    (w : Launch F J s (radius n) R d (LaunchTest.tolerance n) X Z)
    (v : volume.real (together s (scope n R) X Z) ≤ allowance n)
    (i : ∀ y ∈ U, supported F.extended y ∧ y ∈ J ∧
      dual F.extended s (radius n) X Z y (fun _ => True)) :
    (Initial.law F.extended).real U ≤ 4*smallCost n := by
  let B := F.extended
  let E (Q : ℝ → Prop) := {y ∈ U | dual B s (radius n) X Z y Q}
  let l := short n
  let r := medium n
  let A := E (· ≤ l)
  let C := E (fun x => l ≤ x ∧ x ≤ r)
  let D := E (fun x => r ≤ x ∧ x ≤ d)
  let G := E (d ≤ ·)
  have h : U ⊆ (A ∪ C) ∪ (D ∪ G) := by
    intro y hy
    obtain ⟨_,_,t,ht,u,hu,_,k⟩ := i y hy
    rcases le_total |u-t| l with a|a
    · exact Or.inl (Or.inl ⟨hy,t,ht,u,hu,a,k⟩)
    rcases le_total |u-t| r with b|b
    · exact Or.inl (Or.inr ⟨hy,t,ht,u,hu,⟨a,b⟩,k⟩)
    rcases le_total |u-t| d with c|c
    · exact Or.inr (Or.inl ⟨hy,t,ht,u,hu,⟨b,c⟩,k⟩)
    exact Or.inr (Or.inr ⟨hy,t,ht,u,hu,c,k⟩)
  have m : l ≤ r := short_medium g.base
  have o : r ≤ d := g.mend
  have p := radius_pos g.pos
  have z := scale_pos g.pos
  have u : s ∈ Icc 0 B.T := hs
  have a : (Initial.law B).real A ≤ smallCost n :=
    (close (U:=A) u g.bound z hx hz p (by linarith [g.room,short_pos g.pos]) v
      (fun _ a => ⟨(i _ a.1).1,a.2⟩)).trans g.near
  have c : (Initial.law B).real C ≤ smallCost n := by
    refine (middle u g.bound z hx hz p g.room (medium_pos g.pos).le
      (by exact le_trans (by gcongr) g.localBound) ?_).trans g.mid₀
    rintro y ⟨b,t,ht,v,hv,⟨q,r⟩,j⟩
    exact ⟨(i y b).1,t,ht,v,hv,q,r,j⟩
  have k : radius n ≤ medium n/4 := g.room.trans (by gcongr)
  have e : (Initial.law B).real D ≤ smallCost n := by
    have de := (medium_pos g.pos).le.trans o
    refine (middle u g.bound z hx hz p k de g.localBound ?_).trans
      ((mul_le_of_le_one_right (mul_nonneg (mul_nonneg (mid_nn _ _) (pow_nonneg p.le _)) (inv_nonneg.mpr (pow_nonneg (medium_pos g.pos).le _))) g.horizon).trans g.mid₁)
    rintro y ⟨b,t,ht,v,hv,⟨q,r⟩,j⟩
    exact ⟨(i y b).1,t,ht,v,hv,q,r,j⟩
  have f : (Initial.law B).real G ≤ smallCost n :=
    (remote (U:=G) hs g.bound z hx p (k.trans (by gcongr)) w
      (fun _ a => ⟨(i _ a.1).1,(i _ a.1).2.1,a.2⟩)).trans g.far
  exact ((measureReal_mono (μ:=Initial.law B) h).trans (measureReal_union_le ..)).trans
    ((add_le_add ((measureReal_union_le ..).trans (add_le_add a c))
      ((measureReal_union_le ..).trans (add_le_add e f))).trans_eq (by ring))

end Budget

end
end CoulombR12.Fan
