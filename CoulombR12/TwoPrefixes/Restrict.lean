import CoulombR12.TwoPrefixes.Scene

/-! Enclose a set in the closed portion of the main interval shared by both prefixes. The width integrand is nonnegative there. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.TwoPrefixes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background
open scoped RealInnerProductSpace Interval
open Passages PulseDetails CoulombR3.Section2.Repeat
variable {n k : ℕ} {P : GroupSystem n} {Q : GroupSystem k}
  {e : LocalEdge P} {f : LocalEdge Q}
  {F : Profile P e.left e.right} {G : Profile Q f.left f.right}
  {B : VlasovBackground} {T Tbar A₀ K L Θ R ℓ H M A β W γ ε s t b d : ℝ}
  {J : Set ℝ} {a : Constants T}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

theorem restrict {r q : ℝ → ℝ} (h : Regular s r) (g : Regular t q)
    (lp : 0 < L) (kp : 0 ≤ K) (hp : 0 < H)
    (db : d ≤ b) (dn : 0 ≤ d) (hi : b ≤ min s t) (sub : J ⊆ Icc d b) (τ : ℝ) :
    (∫ x in J, (1 + |x-τ|/H)*secantKernel K L (r x) (q x)) ≤
      ∫ x in d..b, (1 + |x-τ|/H)*secantKernel K L (r x) (q x) := by
  have r' : Regular b r := ⟨h.cont.mono (Icc_subset_Icc_right (hi.trans (min_le_left ..))),
    fun _ ht => h.pos _ (Icc_subset_Icc_right (hi.trans (min_le_left ..)) ht)⟩
  have q' : Regular b q := ⟨g.cont.mono (Icc_subset_Icc_right (hi.trans (min_le_right ..))),
    fun _ ht => g.pos _ (Icc_subset_Icc_right (hi.trans (min_le_right ..)) ht)⟩
  have y : Icc d b ⊆ Icc 0 b := Icc_subset_Icc_left dn
  have int : ContinuousOn
      (fun x => (1 + |x-τ|/H)*secantKernel K L (r x) (q x)) (Icc d b) :=
    (continuousOn_const.add ((continuousOn_id.sub continuousOn_const).abs.div_const H)).mul
      ((Repeat.continuous lp r' q' K).mono y)
  rw [intervalIntegral.integral_of_le db,← integral_Icc_eq_integral_Ioc]
  apply setIntegral_mono_set (int.integrableOn_compact isCompact_Icc) _ sub.eventuallySubset
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  refine Eventually.of_forall (fun x hx => ?_)
  unfold secantKernel
  positivity [r'.pos x (y hx),q'.pos x (y hx)]

theorem enclose (w : Main a F J) (i : J ⊆ Icc 0 P.t₁) (j : J ⊆ Icc 0 Q.t₁)
    (ne : J.Nonempty) :
    ∃ d b : ℝ, 0 ≤ d ∧ d ≤ b ∧ b ≤ min P.t₁ Q.t₁ ∧ J ⊆ Icc d b ∧ Main a F (Icc d b) := by
  let d := max 0 (F.tau-a.lag)
  let b := min (min P.t₁ Q.t₁) (F.tau+a.lag)
  have sub : J ⊆ Icc d b := by
    intro x hx
    obtain ⟨l,u⟩ := abs_le.mp (w x hx)
    exact ⟨max_le (i hx).1 (by linarith),le_min (le_min (i hx).2 (j hx).2) (by linarith)⟩
  refine ⟨d,b,le_max_left ..,nonempty_Icc.mp (ne.mono sub),min_le_left ..,sub,?_⟩
  intro x hx
  have l : F.tau-a.lag ≤ x := (le_max_right ..).trans hx.1
  have u : x ≤ F.tau+a.lag := hx.2.trans (min_le_right ..)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end CoulombR12.TwoPrefixes
