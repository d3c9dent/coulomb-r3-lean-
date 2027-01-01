import CoulombR12.Jump.Conditional
import CoulombR12.Probe.Direct

/-! Integration in the hard coordinate and both ordinary coordinates. Projection of the direct part precedes integration in the launch date. -/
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
open Probe
variable {M₀ : ℝ≥0∞} {G : Gate P} {L : Set (Launch × RoughPin)}

def bill (P : Density T) (A C D R δ p₀ p₁ p₂ r level : ℝ) (W M : ℝ≥0∞) :=
  Gate.amount P D δ p₁ r level * M + fee P A C D R δ p₀ p₂ W M * ENNReal.ofReal T

theorem restrict_date (rp : 0 < R) (m : MeasurableSet L)
    (l : ∀ a ∈ Icc 0 T, ((roughPinVelocityLaw R).prod ν)
      {w | ((a,w.1),w.2) ∈ L} ≤ W) :
    ((Fork.law T R).prod ν) L ≤ W * ENNReal.ofReal T := by
  have := Fork.velocity_finite rp
  have b := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (times T) (roughPinVelocityLaw R) ν)
  unfold Fork.law
  rw [← b.measure_preimage m.nullMeasurableSet,Measure.prod_apply (b.measurable m)]
  rw [← Fork.time_size T, ← setLIntegral_const,Measure.restrict_univ]
  exact setLIntegral_mono' measurableSet_Icc l

def tested (G : Gate P) (F : RoughPin → Force T) (X : ℝ → PhasePoint)
    (x : R3) (Z : ℝ → R3) (C D R h η δ : ℝ) (l : Launch) (e : RoughPin) :=
  δ ≤ ‖l.2‖ ∧ ‖l.2‖ ≤ R ∧ ∃ s, G.Prefix X x Z s ∧
    Seen P F Z G.inner C D h η δ l.1 s (origin X x l.1 l.2) e

theorem integrate (u : Data P F Z A C D R h η δ p₀ p₁ p₂ ν W M₀)
    (con : Continuous X) (pp : 0 < p₁) (ps : p₁ ≤ δ)
    (rp : 0 < r) (b : p₁+G.drift ≤ G.radius) (m : MeasurableSet L)
    (g : ∀ w ∈ L, tested G F X x Z C D R h η δ w.1 w.2) :
    ((Fork.law T R).prod ν) L ≤ bill P A C D R δ p₀ p₁ p₂ r G.level W M₀ := by
  let μ := Fork.law T R
  let A₀ := G.admitted X x Z D δ p₁
  let B := toMeasurable μ A₀
  have n : MeasurableSet (B ×ˢ (univ : Set RoughPin)) :=
    (measurableSet_toMeasurable μ _).prod MeasurableSet.univ
  refine separate m n ((measure_mono inter_subset_right).trans ?_)
    (restrict_date u.rad (m.diff n) ?_)
  · have j : μ B ≤ Gate.amount P D δ p₁ r G.level := by
      rw [show μ B = μ A₀ from measure_toMeasurable ..]
      exact G.total con x u.cont u.lip u.rate.dn pp ps u.rad rp b
    rw [Measure.prod_prod]
    exact mul_le_mul' j u.total
  intro a ha
  refine fixed u ha X x ((m.diff n).preimage
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) ?_
  intro w v
  obtain ⟨e,t,s,o,h⟩ := g ((a,w.1),w.2) v.1
  refine ⟨h.pin,e,t,(Jump.cases u.rate h u.lip).resolve_left ?_⟩
  intro y
  exact v.2 ⟨subset_toMeasurable μ A₀ (show (a,w.1) ∈ A₀ from
    ⟨s,o,h.launch,h.velocity,y⟩),trivial⟩


end
end CoulombR12.Jump
