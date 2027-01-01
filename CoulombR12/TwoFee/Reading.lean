import CoulombR12.TwoFee.Available

/-! A dyadic reading of an actual time gives the scale hypotheses and the admissible date. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoFee
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open TreeVolume Restoration PinMoment
open TwoChords
open TwoChords.Residence (base thick)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
variable {n : ℕ} {N c R a T A H s t r u x p q P Q d E μ M α δ : ℝ}
    {z y : PhasePoint} {b j : RoughPin} {w C W : ℝ≥0∞}

open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TwoChords.Paper (realPhase)
variable {U : GroupSystem n} {i j₁ : Fin n} {e : LocalEdge U}
    {B : VlasovBackground} {G : Graph.Settings}
open CoulombR3.Section4.Marginal (trial)
open CoulombR12.Tree (μ₀ μ₁)
open CoulombR12.TwoIntegral (History)
variable {σ : ℝ} {F : FlowData a σ} {w₀ : Coordinates.Range} {κ : Calibration F.base}
    {h : History F w₀ G n μ} {X Y : ℝ → PhasePoint}

lemma Test.approx (v : Test E p q z) (r : 0 ≤ E)
    (px : p ≤ P) (g : x ≤ P) (u : x ≤ q) (hw : 0 ≤ H)
    (a : ‖y-z‖ ≤ 2*(H*x)) : Test (E+2*H) P q y := by
  have m := mul_le_mul_of_nonneg_left px r
  have b := mul_le_mul_of_nonneg_left g hw
  have c := mul_le_mul_of_nonneg_left u hw
  constructor
  · exact (norm_le_norm_sub_add y.1 z.1).trans (by
      linarith [show ‖y.1-z.1‖ ≤ 2*(H*x) from (norm_fst_le _).trans a,v.1])
  exact (norm_le_norm_sub_add y.2 z.2).trans (by linarith [show ‖y.2-z.2‖ ≤ 2*(H*x) from (norm_snd_le _).trans a,v.2])

lemma Test.swap (v : Test E p q (z-y)) : Test E p q (y-z) :=
  v.sign (.inr (neg_sub _ _).symm)

lemma nearby (t₀ : t ∈ Icc (-a) U.t₁) (x : PairKernel.Admit a U H μ i X)
    (y : PairKernel.Admit a U H μ j₁ Y) :
    ‖(X t - Y t) - castPin t (realPhase U i j₁ t)‖ ≤ 2*(H*thick μ U.N) := by
  rw [realPhase,Kick.cast_sub,sub_sub_sub_comm,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (x.near _ t₀) (y.near _ t₀))

structure Reading (h : History F w₀ G n μ) (e : LocalEdge h.P) (t p q : ℝ) : Prop where
  inside : e.left ∈ h.G.verts
  off : some e ≠ h.o
  date : t ∈ Icc (-a) h.P.t₁
  bin : Bin n (realPhase h.P e.left e.right t) p q

namespace Reading
variable {e : LocalEdge h.P} (v : Reading h e t p q)
include v
lemma dyadic (m : p ≤ P) : PairKernel.Dyadic e P q := by
  have u := v.bin
  rw [←h.count] at u
  refine ⟨t,v.date.2,u.p₁.trans m,?_⟩
  rw [LocalEdge.hatQ,min_eq_right (max_le v.date.2 h.tr.pos.le)]
  exact ⟨u.q₁,u.q₂⟩

lemma ranges (z : Available F w₀ G n) :
    realPhase h.P e.left e.right t ∈ FreePin.phase n (infR F.base w₀.β) (spanR F.base w₀.β) ∧
      base μ n ≤ p ∧ thick μ n ≤ q := by
  have y := z.here h e v.date.2
  have m := y.phase
  have u := y.lower
  rw [h.count] at m u
  have g : TreeVolume.scale n (realPhase h.P e.left e.right t) =
      h.P.qScale e.left e.right (pin t) := by rw [←h.count];rfl
  exact ⟨m,(z.lower h e v.date.2 v.inside v.off).trans v.bin.p₁,
    (z.small h).trans ((u.trans_eq g.symm).trans v.bin.q₁)⟩

lemma valid : t ∈ Kick.span (Monitor.clock F) :=
  ⟨v.date.1,v.date.2.trans h.tr.first.mem.2⟩

end Reading

end
end CoulombR12.TwoFee
