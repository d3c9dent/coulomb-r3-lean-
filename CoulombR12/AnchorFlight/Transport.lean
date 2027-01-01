import CoulombR12.AnchorFlight.Advance

/-! Both components after deleting the anchor, including signed dates, restored pins and a uniform bound after the witnessing prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval ContDiff
open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open CoulombR3.Section2.Particles Section2.Sync Diagonal Orbit Coordinates PinMoment
open TreeVolume TreeVolume.Kick
open Passages (Profile)
open Passages.Angles (Calibration)
open Anchor
open Restoration (R Rp single edgeX one_cont)
variable {n m k : ℕ} {P : GroupSystem n} {B : CoulombR12.IntervalBackground}
  {w : Coordinates.Range} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right}
  {i j : Fin n} {N M Y Z C H A D L κ ξ ψ ν ρ η μ χ δ σ ε Q W S u s t : ℝ}
  {x y : Pair} {z z' : PhasePoint}
  {V I : Type} {G : SimpleGraph V}

open VelocityTest Restoration
open Anchor.Frame (cascadeOnInterval cascade_geOnInterval smooth_boundedOnInterval)
variable [Fintype V] [DecidableEq V] [Fintype I]
    {p : I → RoughPin} {φ : V → Fin n} {U : RoughSpatialField}
    {X : ℝ → Pair} {H₁ D₁ : ℝ} {f : Anchor.Frame G I}

lemma transport (h : Anchor.Frame G I) (pr : Restore.Actual B.toVlasovBackground P) (fld : Kick.FieldOnInterval B U)
    (true₁ : h.TracksOnInterval B P φ X W H₁) (m : h.PinsCloseOnInterval B P φ p D₁)
    (x₀ : 0 ≤ H₁) (d : 0 ≤ D₁) (w₀ : 0 ≤ W) (y : V) (t : ℝ) (ht : t ∈ Icc (-B.Tbar) P.t₁) :
    ‖h.walkOnInterval B U X p y t - actual P (φ y) t‖ ≤ cascadeOnInterval B (G.dist h.left y) H₁ D₁ W := by
  induction y using WellFounded.induction (measure (G.dist h.left)).wf generalizing t with
  | h y ih =>
    have a := cascade_geOnInterval B (G.dist h.left y) x₀ d w₀
    by_cases e : y = h.left
    · subst y
      rw [h.walk_leftOnInterval]
      exact (true₁.first _ ht).trans (by linarith)
    by_cases b : y = h.right
    · subst y
      rw [h.walk_rightOnInterval]
      exact (true₁.second _ ht).trans (by linarith)
    have g : h.free y := ⟨e,b⟩
    let j := h.idx y
    let s := (p j).1
    obtain ⟨hs,acc⟩ := h.directsOnInterval g m
    have stepOnInterval := h.below y e
    have v := ih (h.pred y) (show G.dist h.left (h.pred y) < G.dist h.left y from
      Nat.lt_of_succ_le stepOnInterval.le) s hs
    let k := G.dist h.left (h.pred y)
    have close : ‖h.walkOnInterval B U X p y s-actual P (φ y) s‖ ≤ cascadeOnInterval B k H₁ D₁ W + D₁ := by
      have u : h.walkOnInterval B U X p y s-actual P (φ y) s =
          h.walkOnInterval B U X p (h.pred y) s - actual P (φ (h.pred y)) s +
          (h.direct j (p j).2 - (actual P (φ y) s-actual P (φ (h.pred y)) s)) := by
        have e : h.walkOnInterval B U X p y s = h.walkOnInterval B U X p (h.pred y) s + h.direct j (p j).2 :=
          h.stepOnInterval g B U X p
        rw [e];abel
      rw [u]
      exact (norm_add_le ..).trans (add_le_add v acc)
    rw [h.walk_freeOnInterval g] at close ⊢
    refine (smooth _ fld (true₁.others y g) pr hs ht).trans ?_
    rw [←stepOnInterval,cascadeOnInterval,pow_succ]
    have a := cascade_geOnInterval B k x₀ d w₀
    unfold cascadeOnInterval k at a close
    linarith only [mul_le_mul_of_nonneg_left close (amp_posOnInterval B).le,
      mul_le_mul_of_nonneg_left a (amp_posOnInterval B).le,mul_nonneg (amp_posOnInterval B).le x₀]

lemma uniform (fld : Kick.FieldOnInterval B U)
    (b : ∀ t ∈ Kick.spanOnInterval B, ‖X t‖ ≤ Y)
    (c : ∀ y, ‖f.walkOnInterval B U X p y 0‖ ≤ 1+Z)
    (y : V) (t : ℝ) (ht : t ∈ Kick.spanOnInterval B) :
    ‖f.walkOnInterval B U X p y t‖ ≤ max Y (2*(1+Z)+B.L0) := by
  by_cases i : y = f.left
  · rw [i,f.walk_leftOnInterval]
    exact ((norm_fst_le _).trans (b _ ht)).trans (le_max_left ..)
  by_cases j : y = f.right
  · rw [j,f.walk_rightOnInterval]
    exact ((norm_snd_le _).trans (b _ ht)).trans (le_max_left ..)
  have e : f.free y := ⟨i,j⟩
  rw [f.walk_freeOnInterval e]
  refine (smooth_boundedOnInterval fld _ ht).trans (le_trans ?_ (le_max_right ..))
  have a := c y
  rw [f.walk_freeOnInterval e] at a
  exact add_le_add (mul_le_mul_of_nonneg_left a (by norm_num)) le_rfl

def fee (cal : Calibration B.toVlasovBackground) (M : ℝ) (m : ℕ) :=
  (16*VelocityTest.ampOnInterval B)^m*(pairFee cal M+3)

omit [Fintype V] [DecidableEq V] [Fintype I] in
lemma pairFee_pos (cal : Calibration B.toVlasovBackground) (mp : 0 ≤ M) :
    0 < pairFee cal M := by unfold pairFee;positivity [rate_pos cal mp]

omit [Fintype V] [DecidableEq V] [Fintype I] in
lemma fee_pos (cal : Calibration B.toVlasovBackground) (mp : 0 ≤ M) (m : ℕ) :
    0 < fee cal M m := by unfold fee;positivity [pairFee_pos cal mp,amp_posOnInterval B]

omit [Fintype I] in
lemma affordable (f : Anchor.Frame G I) (card : Fintype.card V ≤ m)
    (mp : 0 ≤ M) (np : 0 < N) (cal : Calibration B.toVlasovBackground) (χ : ℝ) (y : V) :
    cascadeOnInterval B (G.dist f.left y) (pairFee cal M*R (2*χ) N) (2*R (2*χ) N) (R (2*χ) N) ≤
      fee cal M m * R (2*χ) N := by
  have r := Rp (2*χ) np
  have p := pairFee_pos cal mp
  unfold fee cascadeOnInterval
  rw [mul_assoc ((16*VelocityTest.ampOnInterval B)^m)]
  exact mul_le_mul (pow_le_pow_right₀ (by linarith [amp_oneOnInterval B])
    ((path_short f.layout.tree f.left y).le.trans card))
    (by linarith) (by positivity) (by positivity [amp_posOnInterval B])

end
end CoulombR12.AnchorFlight
