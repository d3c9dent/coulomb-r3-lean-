import CoulombR12.Jump.Average
import CoulombR12.Jump.Flight

/-! The effective velocity translation depends on the hard pin and the two signs. All pulse assumptions are local to a retained pin. -/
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

def reverse (H : Force T) : Force T := ⟨fun u => -H.g u,H.int.neg⟩

def input (P : Density T) (F : RoughPin → Force T) (e : RoughPin) (a : ℝ) (z : PhasePoint) :=
  (reverse (F e)).go P a e.1 z

def output (P : Density T) (F : RoughPin → Force T) (e : RoughPin) (a : ℝ)
    (z : PhasePoint) (t : ℝ) := (F e).go P e.1 t (input P F e a z + e.2)

def kick (F : RoughPin → Force T) (d f : ℝ) (e : RoughPin) :=
  e.2.2 + (∫ u in e.1..e.1+d, (F e).g u) + ∫ u in e.1..e.1+f, (F e).g u

def signed (h d : ℝ) := d = h ∨ d = -h

lemma same (F : RoughPin → Force T) (d : ℝ) (e : RoughPin) :
    kick F d d e = roughKick (fun y => (F y).g) d e := by
  simp only [kick,roughKick,two_smul,add_assoc]

lemma kick_meas (m : Measurable (fun z : RoughPin × ℝ => (F z.1).g z.2)) (d f : ℝ) :
    Measurable (kick F d f) := by
  have b (r : ℝ) := rough_measurable_interval (f:=fun y => (F y).g) m
    (measurable_fst (α:=ℝ) (β:=PhasePoint)) (measurable_fst.add_const r)
  exact (measurable_snd.snd.add (b d)).add (b f)

lemma date (hn : 0 ≤ h) (hδ : h ≤ δ) (i : e.1 ∈ Icc δ (T-δ)) (b : signed h d) :
    e.1+d ∈ Icc 0 T := by
  rcases b with rfl | rfl <;> constructor <;> linarith [i.1,i.2]

lemma rotate (hn : 0 ≤ h) (hδ : h ≤ δ) (i : e.1 ∈ Icc δ (T-δ))
    (b : signed h d) (c : signed h f)
    (g : SO) (m : ∀ u, (F (act (g,e))).g u = matrix g ((F e).g u)) :
    kick F d f (act (g,e)) = matrix g (kick F d f e) := by
  have t : e.1 ∈ Icc 0 T := ⟨by linarith [i.1],by linarith [i.2]⟩
  have v (r) (l : signed h r) : IntervalIntegrable (F e).g volume e.1 (e.1+r) :=
    ((F e).int.mono_set (uIcc_subset_Icc t (date hn hδ i l))).intervalIntegrable
  simp only [kick,m,map_add,show (act (g,e)).1 = e.1 from rfl,show (act (g,e)).2.2 = matrix g e.2.2 from rfl,(matrix g).intervalIntegral_comp_comm (v d b),
    (matrix g).intervalIntegral_comp_comm (v f c)]

structure Admits (F : RoughPin → Force T) (e : RoughPin) (C h η δ : ℝ) : Prop where
  inside : e.1 ∈ Icc δ (T-δ)
  shift : ‖e.2.1‖ ≤ η
  vel : ‖e.2.2‖ ≤ C
  mass : (F e).cost ≤ C
  tail : (∫ u in {u ∈ Icc 0 T | h ≤ |u-e.1|}, ‖(F e).g u‖) ≤ C*h
  lower : ∀ d, signed h d → δ / C ≤ ‖kick F d d e‖
  equiv : ∀ g y, act (g,y) = e → ∀ u, (F e).g u = matrix g ((F y).g u)


end
end CoulombR12.Jump
