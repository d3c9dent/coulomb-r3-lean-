import CoulombR12.Jump.Fibers
import CoulombR12.Jump.Split
import CoulombR12.Jump.Clock

/-! Integration of the snapshot and four sign tests at fixed ordinary time and fixed spatial translation. -/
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
variable {ν : Measure RoughPin} [IsFiniteMeasure ν] {E : Set (R3 × RoughPin)}
    {W : ℝ≥0∞}

def possible (P : Density T) (F : RoughPin → Force T) (Z : ℝ → R3)
    (a D δ h p₀ p₂ : ℝ) (z : PhasePoint) (e : RoughPin) :=
  closeAt P Z a p₀ z e ∨ ∃ d, signed h d ∧ ∃ f, signed h f ∧ largeAt P F Z a D δ p₂ d f z e

def four (b : ℝ≥0∞) := b+b+(b+b)

theorem alternatives (P : Density T) (ha : a ∈ Icc 0 T) (X : ℝ → PhasePoint) (x : R3)
    (i : invariant ν) (r : Rates P C D h η δ p₀ p₁ p₂) (rp : 0 < R)
    (pp : 0 < p₂) (pu : (growth P+1)*p₂ ≤ 1) (qp : 0 < p₀) (l : Branch.Speed Z T D)
    (c : Continuous Z) (f : Measurable (fun z : RoughPin × ℝ => (F z.1).g z.2))
    (m : MeasurableSet E)
    (g : ∀ w ∈ E, Admits F w.2 C h η δ ∧ w.1 ∈ good (Fork.cut P X x ha) w.2.1 R δ ∧
      possible P F Z a (cap P D C) δ h p₀ p₂ (Fork.base X x a + (0,w.1)) w.2) :
    ((roughPinVelocityLaw R).prod ν) E ≤ nearPrice P R δ p₀ * ν univ +
      four (ENNReal.ofReal (tariff P R (cap P D C) * p₂ / δ^19) * ν univ) := by
  let z := fun w : R3 × RoughPin => Fork.base X x a + (0,w.1)
  have j : Measurable z := measurable_const.add (measurable_const.prodMk measurable_fst)
  let B := {w : R3 × RoughPin | closeAt P Z a p₀ (z w) w.2}
  have bm : MeasurableSet B := near_hit_meas P c measurable_const j measurable_snd p₀
  refine separate m bm (snapped (k:=Fork.cut P X x ha) Z r.δpos r.unit rp qp (m.inter bm) ?_) ?_
  · intro w u
    have y := inside (g w u.1).1 r.δpos
    refine ⟨y,(g w u.1).2.1,?_⟩
    rw [Fork.cut_eq P X x ha y]
    exact u.2
  let A := fun d f => {w : R3 × RoughPin |
    largeAt P F Z a (cap P D C) δ p₂ d f (z w) w.2}
  have am (d u) : MeasurableSet (A d u) := big_meas P c f measurable_const j measurable_snd _ _ _ _ _
  refine signs (P:=fun d => {w | ∃ u, signed h u ∧ w ∈ A d u}) (h:=h) (m.diff bm)
    (fun d => any_sign (am d)) (fun w o => (g w o.1).2.2.resolve_left o.2) ?_
  intro d b S s sm so
  refine signs (P:=A d) (h:=h) sm (am d) (fun _ y => so y) ?_
  intro u y L t lm lo
  refine one_side (F:=F) P ha X x i r rp pp pu l b y lm ?_
  intro w h
  exact ⟨(g w (s (t h)).1).1,(g w (s (t h)).1).2.1,lo h⟩


end
end CoulombR12.Jump
