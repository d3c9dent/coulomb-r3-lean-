import CoulombR12.Jump.Alternatives

/-! A hard pin and a preceding signed velocity, at fixed positive ordinary date. The bad-time exclusion is paid just once, before testing any sign. -/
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

def fee (P : Density T) (A C D R δ p₀ p₂ : ℝ) (W M : ℝ≥0∞) :=
  W*(ENNReal.ofReal (A*(2*δ))*ENNReal.ofReal (Route.size R)) +
  (nearPrice P R δ p₀ * M +
    four (ENNReal.ofReal (tariff P R (cap P D C) * p₂ / δ^19) * M))

structure Data (P : Density T) (F : RoughPin → Force T) (Z : ℝ → R3)
    (A C D R h η δ p₀ p₁ p₂ : ℝ) (ν : Measure RoughPin) (W M : ℝ≥0∞) : Prop where
  rot : invariant ν
  rate : Rates P C D h η δ p₀ p₁ p₂
  rad : 0 < R
  post : 0 < p₂
  small : (growth P+1)*p₂ ≤ 1
  pre : 0 < p₀
  lip : Branch.Speed Z T D
  cont : Continuous Z
  pulse : Measurable (fun z : RoughPin × ℝ => (F z.1).g z.2)
  bad : Fork.BadLength P A
  time : Clock ν W
  total : ν univ ≤ M

variable {M₀ : ℝ≥0∞}

theorem fixed (u : Data P F Z A C D R h η δ p₀ p₁ p₂ ν W M₀)
    (ha : a ∈ Icc 0 T) (X : ℝ → PhasePoint) (x : R3)
    (m : MeasurableSet E)
    (g : ∀ w ∈ E, Admits F w.2 C h η δ ∧ δ ≤ ‖w.1‖ ∧ ‖w.1‖ ≤ R ∧
      possible P F Z a (cap P D C) δ h p₀ p₂ (Fork.base X x a + (0,w.1)) w.2) :
    ((roughPinVelocityLaw R).prod ν) E ≤ fee P A C D R δ p₀ p₂ W M₀ := by
  let k := Fork.cut P X x ha
  have i := crit_meas k δ
  refine separate m i ((measure_mono inter_subset_right).trans
    (crit_cost u.bad u.time k u.rate.δpos u.rad)) ?_
  have e := alternatives P ha X x u.rot u.rate u.rad u.post u.small u.pre u.lip
    u.cont u.pulse (m.diff i) (fun w b => by
      obtain ⟨v,f,j,r⟩ := g w b.1
      exact ⟨v,⟨f,j,b.2⟩,r⟩)
  refine e.trans ?_
  unfold four
  have := u.total
  gcongr


end
end CoulombR12.Jump
