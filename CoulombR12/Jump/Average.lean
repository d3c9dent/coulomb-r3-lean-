import CoulombR12.Jump.Large

/-! Averaging rotates just the hard pin. The ordinary velocity is grouped with Haar and the hard time remains fixed. -/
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
variable {ν : Measure RoughPin} {E : Set (R3 × RoughPin)} {K : ℝ≥0∞}

def invariant (ν : Measure RoughPin) :=
  ∀ g : SO, MeasurePreserving (fun x => act (g,x)) ν ν

theorem joint [IsFiniteMeasure ν] (i : invariant ν) :
    MeasurePreserving act (haar.prod ν) ν := by
  refine ⟨act_cont.measurable,?_⟩
  ext S h
  rw [Measure.map_apply act_cont.measurable h,Measure.prod_apply (act_cont.measurable h)]
  have b (g : SO) :
      ν (Prod.mk g ⁻¹' (act ⁻¹' S)) = ν S := (i g).measure_preimage h.nullMeasurableSet
  simp_rw [b,lintegral_const,measure_univ,mul_one]

def turn (z : (R3 × SO) × RoughPin) : R3 × RoughPin := (z.1.1, act (z.1.2,z.2))

theorem average [IsFiniteMeasure ν] (i : invariant ν) (rp : 0 < R)
    (m : MeasurableSet E)
    (u : ∀ y : RoughPin, ((roughPinVelocityLaw R).prod haar)
      {e | (e.1,act (e.2,y)) ∈ E} ≤ K) :
    ((roughPinVelocityLaw R).prod ν) E ≤ K * ν univ := by
  have := Fork.velocity_finite rp
  have b : MeasurePreserving turn (((roughPinVelocityLaw R).prod haar).prod ν)
      ((roughPinVelocityLaw R).prod ν) :=
    ((MeasurePreserving.id _).prod (joint i)).comp (measurePreserving_prodAssoc _ _ _)
  rw [← b.measure_preimage m.nullMeasurableSet]
  exact Fork.cols (b.measurable m) MeasurableSet.univ (fun _ _ => trivial) (fun y _ => u y)

def jump (j : R3) (y : PhasePoint) : PhasePoint := y + (0,j)

theorem averaged [IsFiniteMeasure ν] (i : invariant ν)
    (dp : 0 < δ) (du : δ ≤ 1) (rp : 0 < R) (dn : 0 ≤ D)
    (pp : 0 < p) (pu : (growth P+1)*p ≤ 1) (f : Branch.Speed Z T D)
    (m : MeasurableSet E) (J : RoughPin → R3)
    (eq : ∀ v g y, (v,act (g,y)) ∈ E → J (act (g,y)) = matrix g (J y))
    (e : ∀ z ∈ E, z.2.1 ∈ Icc 0 T ∧ z.1 ∈ good k z.2.1 R δ ∧ δ^6 ≤ ‖J z.2‖ ∧
      jump (J z.2) (k.parent z.1 z.2.1) ∈ visits P Z z.2.1 D p) :
    ((roughPinVelocityLaw R).prod ν) E ≤ ENNReal.ofReal (tariff P R D * p / δ^19) * ν univ := by
  apply average i rp m
  intro y
  let U : Set (R3 × SO) := {w | (w.1,act (w.2,y)) ∈ E}
  by_cases o : U.Nonempty
  · obtain ⟨w,h⟩ := o
    have b := e (w.1,act (w.2,y)) h
    have q : δ^6 ≤ ‖J y‖ := by
      have a := (iso w.2).dist_eq (J y) 0
      rw [map_zero,dist_zero_right,dist_zero_right] at a
      exact b.2.2.1.trans_eq ((congrArg norm (eq _ _ _ h)).trans a)
    have mm : MeasurableSet U := m.preimage (measurable_fst.prodMk
      (act_cont.measurable.comp (measurable_snd.prodMk measurable_const)))
    refine large (k:=k) (σ:=y.1) b.1 dp du rp dn pp pu q f mm
      (fun w h => (e (w.1,act (w.2,y)) h).2.1) ?_
    intro l hl
    have z := (e (l.1,act (l.2,y)) hl).2.2.2
    change jump (J (act (l.2,y))) (k.parent l.1 y.1) ∈ visits P Z y.1 D p at z
    rw [eq _ _ _ hl] at z
    exact z
  change ((roughPinVelocityLaw R).prod haar) U ≤ _
  rw [not_nonempty_iff_eq_empty.mp o,measure_empty]
  exact bot_le


end
end CoulombR12.Jump
