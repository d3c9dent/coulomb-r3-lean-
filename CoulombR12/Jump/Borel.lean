import CoulombR12.Jump.Tests

/-! Borel tests for conditioning. The hit is a projection over a compact time interval, even when the hard pulse is only jointly measurable. -/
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

variable {α : Type*} [MeasurableSpace α] {V : α → PhasePoint} {τ : α → ℝ} {b' : α → RoughPin}

theorem window (P : Density T) (c : Continuous Z) (D p : ℝ) :
    IsClosed {q : ℝ × PhasePoint | q.2 ∈ visits P Z q.1 D p} := by
  let S := {v : (ℝ × PhasePoint) × Icc (0:ℝ) T |
    dist (P.move v.1.1 v.2 v.1.2).1 (Z v.2) ≤ p}
  have m : IsClosed S := isClosed_le
    ((P.move_cont continuous_fst.fst (continuous_subtypeVal.comp continuous_snd)
      continuous_fst.snd).fst.dist (c.comp (continuous_subtypeVal.comp continuous_snd))) continuous_const
  have q : {v : ℝ × PhasePoint | v.2 ∈ visits P Z v.1 D p} =
      {v : ℝ × PhasePoint | ‖v.2.2‖ ≤ D} ∩ Prod.fst '' S := by
    ext z
    constructor
    · rintro ⟨h,t,ht,k⟩
      exact ⟨h,(z,⟨t,ht⟩),k,rfl⟩
    rintro ⟨h,⟨q,t⟩,b,rfl⟩
    exact ⟨h,t,t.property,b⟩
  rw [q]
  exact (isClosed_le continuous_snd.snd.norm continuous_const).inter
    (isClosedMap_fst_of_compactSpace _ m)

theorem moving (P : Density T) (h : Measurable τ) (m : Measurable V)
    {t : α → ℝ} (n : Measurable t) :
    Measurable fun u => P.move (τ u) (t u) (V u) :=
  (P.move_cont (X:=ℝ × ℝ × PhasePoint) continuous_fst continuous_snd.fst
    continuous_snd.snd).measurable.comp (h.prodMk (n.prodMk m))

theorem big_meas (P : Density T) (c : Continuous Z)
    (m : Measurable (fun z : RoughPin × ℝ => (F z.1).g z.2)) (h : Measurable τ)
    (v : Measurable V) (b : Measurable b') (D δ p d f : ℝ) :
    MeasurableSet {u | largeAt P F Z (τ u) D δ p d f (V u) (b' u)} := by
  have r := (kick_meas m d f).comp b
  exact (measurableSet_le measurable_const r.norm).inter
    ((window P c D p).measurableSet.preimage
      (b.fst.prodMk ((moving P h v b.fst).add (measurable_const.prodMk r))))

theorem near_hit_meas (P : Density T) (c : Continuous Z) (h : Measurable τ)
    (v : Measurable V) (b : Measurable b') (p : ℝ) :
    MeasurableSet {u | closeAt P Z (τ u) p (V u) (b' u)} :=
  measurableSet_le ((moving P h v b.fst).fst.dist (c.measurable.comp b.fst)) measurable_const


end
end CoulombR12.Jump
