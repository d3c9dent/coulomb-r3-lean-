import CoulombR12.Inflate.Shell

/-! Only actually enlarged edges incur the new charge. The same majorant controls powers one and five quarters. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Inflate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open Passages CoulombR3.Section3 CoulombR3.Section2.Particles
variable {N Q x y d ζ C A a T R D M L K q : ℝ} {n i j k : ℕ}
    {P : GroupSystem n} {B : VlasovBackground} {e : LocalEdge P}
    {u : Graph.Settings} {E : Type} [MeasurableSpace E]
    {μ : Measure RoughPin} {f : R3 → ℝ}

variable (s : Graph.Setup P) (t : P.t₁ ≥ 0)
include s t

theorem ratio_bounds (B : VlasovBackground) (u : Graph.Settings) (e : LocalEdge P) :
    Graph.ratio B u e P.t₁ ∈ Icc 1 (Graph.ceiling P.N e.initialScale) := by
  have y := s.gain_bounds B u e P.t₁
  have p := s.prefix_pos B u e ⟨t,le_rfl⟩
  exact ⟨s.ratio_lb B u e ⟨t,le_rfl⟩,((div_le_iff₀ p).mpr
    (Graph.boost_le y.1 p.le)).trans y.2⟩

omit s t in
lemma rare (h : Graph.enlarged B u e P.t₁) :
    e.initialScale ≤ topSpeed P.N u.ζ ∧
    Graph.raised B u e P.t₁ ≤ P.N^(-Graph.toll P.N e.initialScale u.κ u.a) := by
  have p := h.2
  rw [Graph.total,ite_eq_right h.1] at p
  refine ⟨?_,(Graph.boosted p).1⟩
  by_contra g
  unfold topSpeed at g
  rw [Graph.raised,Graph.gain,Graph.factor,ite_eq_right g,Graph.boost_one] at p
  exact lt_irrefl _ p

lemma unchanged (a : ¬Marks.marked B u.ψ e) (h : ¬Graph.enlarged B u e P.t₁) :
    Graph.ratio B u e P.t₁ = 1 := by
  have p := s.prefix_pos B u e ⟨t,le_rfl⟩
  have r : ¬Graph.realMass B u e P.t₁ < Graph.total B u e P.t₁ := fun b => h ⟨a,b⟩
  rw [Graph.total,ite_eq_right a] at r
  rw [Graph.ratio,le_antisymm (not_lt.mp r) (Graph.retain ..),div_self p.ne']

lemma domination (h : Graph.enlarged B u e P.t₁) (c : 0 ≤ C)
    (close : d ≤ C*(e.initialScale+tolerance P.N)) :
    (ENNReal.ofReal (Graph.ratio B u e P.t₁))^(5/4:ℝ) ≤ major P.N u.ζ C d ∧
      ENNReal.ofReal (Graph.ratio B u e P.t₁) ≤ major P.N u.ζ C d := by
  obtain ⟨a,b⟩ := ratio_bounds s t B u e
  have p := zero_le_one.trans a
  have v := major_hit P.hN c (s.pos e) (rare h).1 p b close
  rw [ENNReal.ofReal_rpow_of_nonneg p (by norm_num)]
  exact ⟨v,(ENNReal.ofReal_le_ofReal (Real.self_le_rpow_of_one_le a (by norm_num))).trans v⟩

end
end CoulombR12.Inflate
