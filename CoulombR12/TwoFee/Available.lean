import CoulombR12.TwoFee.Law

/-! The physical ranges and the lower radius at every retained sample, uniformly in the history. -/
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

structure Available (F : FlowData a σ) (w₀ : Coordinates.Range)
    (G : Graph.Settings) (n : ℕ) : Prop where
  sample : Spread.Sample n (infR F.base w₀.β) (spanR F.base w₀.β) F.base.T G.Tbar G.A
  here : ∀ {μ} (h : History F w₀ G n μ) (e : LocalEdge h.P) {t : ℝ}, t ≤ h.P.t₁ →
    Ranges h.P F.base G.A w₀.β e.left e.right (pin t)
  lower : ∀ {μ} (h : History F w₀ G n μ) (e : LocalEdge h.P) {t : ℝ}, t ≤ h.P.t₁ →
    e.left ∈ h.G.verts → some e ≠ h.o → base μ n ≤ h.P.r e.left e.right (pin t)
  small : ∀ {μ} (_h : History F w₀ G n μ), thick μ n ≤ (n:ℝ)^(-(1/3:ℝ))

theorem available (F : FlowData a σ) (w₀ : Coordinates.Range) (G : Graph.Settings)
    (κ : Calibration F.base) (supply : κ.Supply.{0} w₀.β) (ap : 0 < G.Tbar) :
    ∀ᶠ n : ℕ in atTop, Available F w₀ G n := by
  have mp : 0 < μ₀ := by norm_num [μ₀,Tree.d₀,Fan.η]
  have sp : 0 < μ₁ := by norm_num [μ₁,μ₀,Tree.d₀,Fan.η]
  have le : μ₁ ≤ μ₀ := by norm_num [μ₁,μ₀,Tree.d₀,Fan.η]
  obtain ⟨rp,cp⟩ := boundsR F.base w₀.β
  filter_upwards [Comparison.controls F w₀ G supply,
    PairKernel.room w₀ κ G mp le_rfl (PairKernel.large F.base w₀),
    PairKernel.room w₀ κ G sp le (PairKernel.large F.base w₀),
    Spread.sampled cp rp ap F.base.hT G.ap] with n f l r m
  refine ⟨m,?_,?_,?_⟩
  · intro μ h e t ht
    have sys : IsPhysicalSystem F.base (trial F.extended n) h.x.val h.P.t₁ h.P := h.tr.orbit
    exact embed_pair sys h.hn G.ap (f h.tr h.start h.delta h.term).groups
      e.property.2.2 ⟨le_max_right ..,max_le ht h.tr.pos.le⟩
  · intro μ h e t ht x z
    have facts := PairKernel.basic h.tr (f h.tr h.start h.delta h.term) supply
    have rm : PairKernel.Room w₀ κ G (PairKernel.size F.base w₀) μ h.P.N := by
      rw [h.count]
      rcases h.range with rfl|rfl <;> assumption
    have y := PairKernel.boundary h.tr h.final h.small h.mode e (.inl x) z
    have b := PairKernel.radius rm facts y
      (show pin t ∈ Icc 0 h.P.t₁ from ⟨le_max_right ..,max_le ht h.tr.pos.le⟩)
    rw [h.count] at b
    apply le_trans _ b
    apply Real.rpow_le_rpow_of_exponent_le m.one
    rcases h.range with rfl|rfl <;> linarith
  intro μ h
  apply Real.rpow_le_rpow_of_exponent_le m.one
  rcases h.range with rfl|rfl <;> norm_num [μ₁,μ₀,Tree.d₀,Fan.η]

end
end CoulombR12.TwoFee
