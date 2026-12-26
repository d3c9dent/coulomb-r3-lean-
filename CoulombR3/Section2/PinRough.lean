import CoulombR3.Section2.PinDensity
import CoulombR3.Section2.RoughEdges
open Set SimpleGraph MeasureTheory Filter Function
open scoped ENNReal RealInnerProductSpace Sym2
namespace CoulombR3.Section2
open CoulombR3.Section1

open FreePin
open Rotation
universe v
set_option linter.unusedVariables false in
set_option maxHeartbeats 5000000 in
theorem proposition_2_6_rough_free
    {c R a T A C : ℝ} (data : RoughFieldData a T)
    (hc0 : 0 < c) (hR : 1 ≤ R) (hA : 0 < A) (hC : 0 < C) :
    let M := max 1 (cost c R T / A)
    let B := data.field
    let h0 : 0 ∈ Icc (-a) T := ⟨neg_nonpos.mpr data.ha.le,data.ha.le.trans data.haT⟩
    let Q := Metric.closedBall (0 : PhasePoint) C
    ∀ᶠ N : ℝ in atTop,
    (let δ := roughDelta N
    let η := C * δ ^ (150 : ℝ)
    let h := N ^ (-(1/4:ℝ))
    ∀ {X : Type v} [Fintype X] [DecidableEq X] (Dtree : SimpleGraph X) (htree : Dtree.IsTree) [DecidableRel Dtree.Adj]
      (root₀ l r : X), l ≠ r → ¬ Dtree.Adj l r →
    ∀ (free : X → Prop) [DecidablePred free] (fixed : {x // ¬ free x} → RoughPin),
    (∀ x, ¬ free x → ∀ y ∈ (treePath Dtree htree root₀ x).support, ¬ free y) →
    ∀ (H : SimpleGraph X), (∀ {v x y}, H.Adj v x → H.Adj v y → x = y) →
    ∀ (F : X → RoughPin → ℝ → R3)
      (hi : ∀ x p, IntegrableOn (F x p) (Icc (-a) T)),
    (∀ x, Measurable (Function.uncurry (F x))) →
    let g := roughIncident Dtree htree root₀ H F hi
    ∀ (z : PhasePoint)
      (τ : X → ℝ) (restrictTo : X → Set RoughPin),
    let ν := fun x => (law N c R a T A (τ x)).restrict (restrictTo x)
    ∀ (valid : X → Set RoughPin) (mv : ∀ x, MeasurableSet (valid x))
    (Qe : X → RoughPin → ℝ) (mq : ∀ x, Measurable (Qe x))
    (support : ∀ x y, y ∈ valid x → y.1 ∈ Icc (-a) T ∧ ‖y.2.2‖ ≤ R)
    (inv : ∀ x y, roughChild Dtree htree root₀ H x y → ∀ g,
      MeasurePreserving (fun p => act (g,p)) (roughInteriorLaw δ T (ν y)) (roughInteriorLaw δ T (ν y)))
    (pin : ∀ x y, roughChild Dtree htree root₀ H x y → ∀ z ∈ valid y,
      z.1 ∈ Icc (-δ) T ∧ Qe y z ≤ 1 ∧
      ‖z.2.1‖ + ‖z.2.2‖ + (∫ t in Icc (-a) T, ‖F y z t‖) ≤ C * Qe y z)
    (kick : ∀ x y, roughChild Dtree htree root₀ H x y → ∀ z ∈ valid y, z.1 ∈ Icc δ (T-δ) →
      ∀ d, d = h ∨ d = -h →
      (∫ t in {t ∈ Icc (-a) T | h ≤ |t-z.1|}, ‖F y z t‖) ≤ C*h ∧
      Qe y z / C ≤ ‖roughKick (F y) d z‖)
    (equiv : ∀ x y, roughChild Dtree htree root₀ H x y → ∀ r z, act (r,z) ∈ valid y →
      (act (r,z)).1 ∈ Icc δ (T-δ) → ∀ t, F y (act (r,z)) t = matrix r (F y z t)),
    (8 ≤ (treePath Dtree htree l r).edges.countP (roughExteriorEdge free) ∨
      ((∀ y, roughPathPin Dtree htree root₀ s(l,r) y → free y) ∧
      (chordCycleLen Dtree s(l,r) ≤ 300 → roughOneHard Dtree htree root₀ H s(l,r)))) →
    let E := {p | roughGlobal Dtree htree root₀ B g h0 (fun _ => z) valid C p ∧
      roughClose Dtree htree root₀ B g h0 (fun _ => z) η l r p ∧
      (¬ 8 ≤ (treePath Dtree htree l r).edges.countP (roughExteriorEdge free) →
        chordCycleLen Dtree s(l,r) ≤ 300 →
        p ∈ roughCycleTest Dtree htree root₀ H B g h0 (fun _ => z) valid Qe C η l r)}
    MeasurableSet E ∧
    Measure.pi (fun x : Subtype free => ν x) (roughPinSection free fixed E) ≤
      roughEdgeCost M ^ Dtree.edgeFinset.card * ENNReal.ofReal (N ^ (-roughD0))) ∧
    (let δ := roughDelta N
    let η := C * δ ^ (150 : ℝ)
    let h := N ^ (-(1/4:ℝ))
    ∀ {X : Type v} [Fintype X] [DecidableEq X] (Dtree : SimpleGraph X) (htree : Dtree.IsTree) [DecidableRel Dtree.Adj]
      (root₀ : X) (P : SimpleGraph X) {r M₀ : ℕ}, 0 < r → FanPathBound P M₀ →
    ∀ chords : Finset (Sym2 X), (∀ e ∈ chords, IsPresentChord Dtree htree P e) →
    packK (2*r) M₀ ≤ chords.card →
    ∀ (H : SimpleGraph X), (∀ {v x y}, H.Adj v x → H.Adj v y → x = y) →
    ∀ (F : X → RoughPin → ℝ → R3)
      (hi : ∀ x p, IntegrableOn (F x p) (Icc (-a) T)),
    (∀ x, Measurable (Function.uncurry (F x))) →
    let g := roughIncident Dtree htree root₀ H F hi
    ∀ (z : PhasePoint)
      (τ : X → ℝ) (restrictTo : X → Set RoughPin),
    let ν := fun x => (law N c R a T A (τ x)).restrict (restrictTo x)
    ∀ (valid : X → Set RoughPin) (mv : ∀ x, MeasurableSet (valid x))
    (Qe : X → RoughPin → ℝ) (mq : ∀ x, Measurable (Qe x))
    (support : ∀ x y, y ∈ valid x → y.1 ∈ Icc (-a) T ∧ ‖y.2.2‖ ≤ R)
    (inv : ∀ x y, roughChild Dtree htree root₀ H x y → ∀ g,
      MeasurePreserving (fun p => act (g,p)) (roughInteriorLaw δ T (ν y)) (roughInteriorLaw δ T (ν y)))
    (pin : ∀ x y, roughChild Dtree htree root₀ H x y → ∀ z ∈ valid y,
      z.1 ∈ Icc (-δ) T ∧ Qe y z ≤ 1 ∧
      ‖z.2.1‖ + ‖z.2.2‖ + (∫ t in Icc (-a) T, ‖F y z t‖) ≤ C * Qe y z)
    (kick : ∀ x y, roughChild Dtree htree root₀ H x y → ∀ z ∈ valid y, z.1 ∈ Icc δ (T-δ) →
      ∀ d, d = h ∨ d = -h →
      (∫ t in {t ∈ Icc (-a) T | h ≤ |t-z.1|}, ‖F y z t‖) ≤ C*h ∧
      Qe y z / C ≤ ‖roughKick (F y) d z‖)
    (equiv : ∀ x y, roughChild Dtree htree root₀ H x y → ∀ r z, act (r,z) ∈ valid y →
      (act (r,z)).1 ∈ Icc δ (T-δ) → ∀ t, F y (act (r,z)) t = matrix r (F y z t)),
    (∀ l r, s(l,r) ∈ chords → chordCycleLen Dtree s(l,r) ≤ 300 →
      roughOneHard Dtree htree root₀ H s(l,r)) →
    let E := {p | roughGlobal Dtree htree root₀ B g h0 (fun _ => z) valid C p ∧
      ∀ l r, s(l,r) ∈ chords → roughClose Dtree htree root₀ B g h0 (fun _ => z) η l r p ∧
        (chordCycleLen Dtree s(l,r) ≤ 300 →
        p ∈ roughCycleTest Dtree htree root₀ H B g h0 (fun _ => z) valid Qe C η l r)}
    MeasurableSet E ∧
    Measure.pi ν E ≤ roughEdgeCost M ^ Dtree.edgeFinset.card *
      ENNReal.ofReal (N ^ (-roughD0 * r))) := by
  intro M B h0 Q
  let D := max 1 (Cden c R a T A)
  have hR' : 0 < R := by linarith
  have ht := data.ha.trans_le data.haT
  filter_upwards [proposition_2_6_rough_edges.{v} (M:=M) (le_max_left ..) data hR' hC
    (A₀:=D) (le_max_left ..) (q:=3) (by norm_num),eventually_ge_atTop (3:ℝ),eventually_ge_atTop c] with N bounds hn hnc
  have hN : 0 < N := by linarith
  have hs := (div_le_one hN).mpr hnc
  have HL : 0 ≤ Real.log N := by linarith [one_lt_log_of_three_le hn]
  have mass (s : ℝ) (U : Set RoughPin) :
      ((law N c R a T A s).restrict U) univ ≤ ENNReal.ofReal M :=
    (restricted_mass hn hc0 hR (hs.trans hR) data.ha ht hA s U).trans
      (ENNReal.ofReal_le_ofReal (le_max_right ..))
  choose m prob dom using fun s => roughdensity hn hc0 hR ht data.ha hA hs s
  have density (s : ℝ) (U : Set RoughPin) :
      (law N c R a T A s).restrict U ≤ ENNReal.ofReal (D * Real.log N ^ (3:ℝ)) • ref a T R (m s) := by
    apply Measure.restrict_le_self.trans
    apply (dom s).trans
    intro W
    rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))) _
  obtain ⟨single,many⟩ := bounds
  constructor
  · intro δ η h X _ _ Dt ht' _ rt l r ne na free _ fixed closed H matchH F hi hf g z τ U ν
    let : ∀ x, IsFiniteMeasure (ν x) := fun x => ⟨(mass (τ x) (U x)).trans_lt ENNReal.ofReal_lt_top⟩
    let : ∀ x, IsProbabilityMeasure (m (τ x)) := fun x => prob _
    exact single Dt ht' rt l r ne na free fixed closed H matchH F hi hf z ν (fun x => m (τ x))
      (fun x => mass _ _) (fun x _ => density _ _)
  · intro δ η h X _ _ Dt ht' _ rt P r m0 hr fan chords hc hk H matchH F hi hf g z τ U ν
    let : ∀ x, IsFiniteMeasure (ν x) := fun x => ⟨(mass (τ x) (U x)).trans_lt ENNReal.ofReal_lt_top⟩
    let : ∀ x, IsProbabilityMeasure (m (τ x)) := fun x => prob _
    exact many Dt ht' rt P hr fan chords hc hk H matchH F hi hf z ν (fun x => m (τ x))
      (fun x => mass _ _) (fun x _ => density _ _)
end CoulombR3.Section2

