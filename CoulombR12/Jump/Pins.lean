import CoulombR12.Jump.Integrate

/-! Return from launch and pulse coordinates to the unaltered joint reference on a signed tree edge pair. -/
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
variable {m n : Measure R3} [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    {B : Set (RoughPin × RoughPin)} {μ : Measure RoughPin} [IsFiniteMeasure μ]
    {α β : ℝ≥0∞}

def kept (G : Gate P) (F : RoughPin → Force T) (X : ℝ → PhasePoint) (Z : ℝ → R3)
    (C D R h η δ : ℝ) (w : RoughPin × RoughPin) :=
  tested G F X w.1.2.1 Z C D R h η δ (Fork.launch w.1) w.2

def pair (v : R3 × Launch × RoughPin) := (Fork.pin v.1 v.2.1,v.2.2)

theorem pair_map (T : ℝ) (j : 0 < R) (m : Measure R3) [IsProbabilityMeasure m]
    (ν : Measure RoughPin) [IsFiniteMeasure ν] :
    MeasurePreserving pair (m.prod ((Fork.law T R).prod ν)) ((Fork.ref T R m).prod ν) := by
  have := Fork.law_finite T j
  exact ((Fork.insert_one T j m).prod (MeasurePreserving.id ν)).comp
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc m _ ν))

theorem pair_bound (u : Data P F Z A C D R h η δ p₀ p₁ p₂ ν W M₀)
    (con : Continuous X) (pp : 0 < p₁) (ps : p₁ ≤ δ)
    (rp : 0 < r) (b : p₁+G.drift ≤ G.radius) (f : MeasurableSet B)
    (g : ∀ w ∈ B, kept G F X Z C D R h η δ w) :
    ((Fork.ref T R m).prod ν) B ≤ bill P A C D R δ p₀ p₁ p₂ r G.level W M₀ := by
  have j := pair_map T u.rad m ν
  have := Fork.law_finite T u.rad
  rw [← j.measure_preimage f.nullMeasurableSet]
  refine (Fork.rows (j.measurable f) MeasurableSet.univ (fun _ _ => trivial)
    (fun x _ => integrate (x:=x) u con pp ps rp b
      ((j.measurable f).preimage (measurable_const.prodMk measurable_id))
      (fun w h => g (pair (x,w)) h))).trans_eq ?_
  rw [measure_univ,mul_one]

theorem signed_pair (f : MeasurableSet B) (l : μ ≤ α • FreePin.ref a T R m)
    (rp : 0 < R)
    (t : ∀ w ∈ B, w.1.1 ∈ Icc 0 T ∧ w.2.1 ∈ Icc δ (T-δ)) :
    (μ.prod ν) B ≤ α * ((Fork.ref T R m).prod (roughInteriorLaw δ T ν)) B := by
  let S := {e : RoughPin | e.1 ∈ Icc δ (T-δ)}
  have sub : B ⊆ Route.phys T ×ˢ S := fun w h => ⟨⟨(t w h).1,trivial⟩,(t w h).2⟩
  have i : μ.restrict (Route.phys T) ≤ α • Fork.ref T R m := by
    refine (Measure.restrict_mono le_rfl l).trans ?_
    rw [Measure.restrict_smul]
    exact Measure.le_iff.mpr fun U _ => mul_le_mul_right (Route.signed_one a T rp m U) _
  have q := Measure.prod_mono i (le_refl (ν.restrict S))
  rw [Measure.prod_smul_left,Measure.prod_restrict] at q
  have z := q B
  rwa [Measure.restrict_apply f,inter_eq_self_of_subset_left sub,smul_apply,smul_eq_mul] at z


end
end CoulombR12.Jump
