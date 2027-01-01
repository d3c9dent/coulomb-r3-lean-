import CoulombR12.Jump.Tests

/-! The near-centre case, either orientation of the small and large jump, and an arbitrary admitting prefix. -/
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

theorem cases (r : Rates P C D h η δ p₀ p₁ p₂) (w : Seen P F Z K C D h η δ a s z e)
    (l : Branch.Speed Z T D) :
    direct P Z K a δ p₁ s z ∨ closeAt P Z a p₀ z e ∨
      ∃ d, signed h d ∧ ∃ f, signed h f ∧ largeAt P F Z a (cap P D C) δ p₂ d f z e := by
  obtain ⟨t,ht,u⟩ := w.hit
  have ht' : t ∈ Icc 0 T := ⟨ht.1,ht.2.trans w.stop⟩
  by_cases near : |t-e.1| ≤ δ^3
  · exact Or.inr (Or.inl (snapshot r w l ht' u near))
  have ha : a ∈ Icc 0 T := ⟨w.launch.1,w.launch.2.trans w.stop⟩
  obtain ⟨d,b,g⟩ := choose_sign (r.width.trans w.separated)
  obtain ⟨f,c,j⟩ := choose_sign (r.gap.trans (le_of_not_ge near))
  by_cases small : ‖kick F d f e‖ ≤ δ^6
  · obtain ⟨sep,o⟩ := same_side w.pin r.hpos b g j w.separated r.lower small
    have v := drop P w.pin r.δpos r.hpos.le r.pn r.cn ha ht' g j z small
    refine Or.inl ⟨recover w.pin r.δpos r.hpos.le ha ht' o w.first w.second v,t,ht,sep,?_⟩
    exact (dist_triangle _ (output P F e a z t).1 _).trans
      ((add_le_add ((dist_comm _ _).trans_le ((le_max_left _ _).trans v)) u).trans r.free)
  refine Or.inr (Or.inr ⟨d,b,f,c,le_of_not_ge small,
    bound P w.pin r.δpos r.hpos.le r.width b c ha w.velocity,t,ht',?_⟩)
  have v := (transfer P w.pin r.δpos r.hpos.le r.pn r.cn ha ht' g j z).2
  exact (dist_triangle _ (output P F e a z t).1 _).trans
    ((add_le_add ((dist_comm _ _).trans_le ((le_max_left _ _).trans v)) u).trans r.big)


end
end CoulombR12.Jump
