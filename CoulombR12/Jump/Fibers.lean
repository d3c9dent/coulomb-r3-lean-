import CoulombR12.Jump.Borel
import CoulombR12.Jump.Cases

/-! Good-time small-ball estimates for the snapshot and for each fixed sign pair, with the native pulse and the unrotated opposite curve. -/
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

def nearPrice (P : Density T) (R δ p : ℝ) :=
  ENNReal.ofReal δ⁻¹ * ENNReal.ofReal (Fork.price (Fork.remainder P) R * p^3 / δ^6)

theorem snapped (Z : ℝ → R3) (dp : 0 < δ) (du : δ ≤ 1) (rp : 0 < R) (pp : 0 < p)
    (m : MeasurableSet E)
    (g : ∀ w ∈ E, w.2.1 ∈ Icc 0 T ∧ w.1 ∈ good k w.2.1 R δ ∧
      dist (k.parent w.1 w.2.1).1 (Z w.2.1) ≤ p) :
    ((roughPinVelocityLaw R).prod ν) E ≤ nearPrice P R δ p * ν univ := by
  have := Fork.velocity_finite rp
  refine Fork.cols m MeasurableSet.univ (fun _ _ => trivial) ?_
  intro y _
  by_cases b : y.1 ∈ Icc 0 T
  · refine (measure_mono ?_).trans (space k b dp du rp.le pp (Z y.1))
    exact fun u h => (g (u,y) h).2
  exact (measure_mono (t:=∅) (fun u h => b (g (u,y) h).1)).trans (by rw [measure_empty]; exact bot_le)

theorem one_side (P : Density T) (ha : a ∈ Icc 0 T) (X : ℝ → PhasePoint) (x : R3)
    (i : invariant ν) (r : Rates P C D h η δ p₀ p₁ p₂) (rp : 0 < R)
    (pp : 0 < p₂) (pu : (growth P+1)*p₂ ≤ 1) (l : Branch.Speed Z T D)
    (b : signed h d) (c : signed h f) (m : MeasurableSet E)
    (g : ∀ w ∈ E, Admits F w.2 C h η δ ∧ w.1 ∈ good (Fork.cut P X x ha) w.2.1 R δ ∧
      largeAt P F Z a (cap P D C) δ p₂ d f (Fork.base X x a + (0,w.1)) w.2) :
    ((roughPinVelocityLaw R).prod ν) E ≤
      ENNReal.ofReal (tariff P R (cap P D C) * p₂ / δ^19) * ν univ := by
  have u : D ≤ cap P D C := by
    unfold cap
    linarith [r.cn,mul_nonneg P.m_nonneg (ha.1.trans ha.2)]
  have t : Branch.Speed Z T (cap P D C) :=
    fun v j s h => (l v j s h).trans (mul_le_mul_of_nonneg_right u (abs_nonneg _))
  refine averaged (k:=Fork.cut P X x ha) i r.δpos r.unit rp (r.dn.trans u)
    pp pu t m (kick F d f) ?_ ?_
  · intro v y z h
    have q := (g (v,act (y,z)) h).1
    exact rotate (e:=z) (F:=F) r.hpos.le r.width q.inside b c y (q.equiv y z rfl)
  intro w h
  obtain ⟨v,o,h₁,h₂⟩ := g w h
  have q := inside v r.δpos
  refine ⟨q,o,h₁,?_⟩
  rw [Fork.cut_eq P X x ha q]
  exact h₂


end
end CoulombR12.Jump
