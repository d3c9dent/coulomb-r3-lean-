import CoulombR12.Directional.Score

/-! Testing three consecutive arcs and zero extension at either endpoint. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Directional
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000

variable {u f g h i j : ℝ → R3}
attribute [local irreducible] m

variable {f₀ u₀ f₁ u₁ : ℝ → R3}

theorem Arc.close (l : Arc f₀ u₀ 0 a) (x : Arc f u a b) (y : Arc f₁ u₁ b S)
    (hl : f₀ 0 = 0) (hlx : f₀ a = f a) (hxy : f b = f₁ b) (hy : f₁ S = 0)
    (sT : S ≤ T) (q : ∀ i, Trial i S → r * kinetic i S ≤ action P i S) :
    0 ≤ score P r f₀ u₀ 0 a + score P r f u a b + score P r f₁ u₁ b S := by
  have e : splice a f₀ f b = f₁ b := by
    rcases x.le.eq_or_lt with j|j
    · subst a; simp [splice,hlx,hxy]
    exact (ite_eq_right j.not_ge).trans hxy
  have h : splice b (splice a f₀ f) f₁ 0 = 0 := by
    simp only [splice,ite_eq_left (l.le.trans x.le),ite_eq_left l.le,hl]
  have k : splice b (splice a f₀ f) f₁ S = 0 := by
    rcases y.le.eq_or_lt with j|j
    · subst S; rw [splice,ite_eq_left le_rfl,e,hy]
    exact (ite_eq_right j.not_ge).trans hy
  rw [← l.score_add P r x hlx le_rfl (y.le.trans sT),
    ← (l.join x hlx).score_add P r y e le_rfl sT]
  exact ((l.join x hlx).join y e).nonneg h k sT q

theorem Arc.zero (h : a ≤ b) : Arc (fun _ => 0) (fun _ => 0) a b :=
  Arc.smooth h continuousOn_const continuousOn_const (fun _ _ => hasDerivAt_const _ _)

@[simp] theorem score_zero (P : Density T) (r a b : ℝ) :
    score P r (fun _ => 0) (fun _ => 0) a b = 0 := by simp [score,integrand]

theorem Arc.extend (x : Arc f u a b) (ha : 0 ≤ a) (hb : b ≤ S) (sT : S ≤ T)
    (e : f a = 0) (k : f b = 0)
    (q : ∀ i, Trial i S → r * kinetic i S ≤ action P i S) :
    0 ≤ score P r f u a b := by
  simpa using (Arc.zero ha).close x (Arc.zero hb) rfl e.symm k rfl sT q

theorem Arc.extend_nn (x : Arc f u a b) (ha : 0 ≤ a) (hb : b ≤ S) (sT : S ≤ T)
    (e : f a = 0) (k : f b = 0) (q : Nonnegative P S) :
    0 ≤ score P 0 f u a b :=
  x.extend ha hb sT e k (fun v t => by simpa using q v t)

end
end CoulombR12.Directional
