import CoulombR12.TwoSheet.Omitted

/-! The two relevant probability marginals in a larger product space. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoSheet
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TreeVolume Restoration PinMoment
open TwoChords
open TwoChords.Paper (Slots clocks realPhase deposit)
open TwoChords.Residence (thick)
open TwoFee
open TwoIntegral (History Scales Supported)
open CoulombR12.Tree (μ₀ μ₁)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
variable {n k : ℕ} {a σ E H d μ M Q R δ t : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {G B D : SimpleGraph V} {x y : V} {e : Sym2 V} {i : I}
    {u : V → Fin n} {L : V → ℝ → PhasePoint}
    {p : I → RoughPin} {φ : Fin 2 → ℝ} {h : History F w A n μ}

variable {J : Type} [Fintype J] {f : J → LocalEdge h.P} {b₀ : Fin 2 ↪ J}
    {S : Set (J → ℝ)} {Z : V → PhasePoint} {τ : Sym2 V → ℝ}
    {U : Set (Joint V)} {Y : (V → PhasePoint) → V → ℝ → PhasePoint}
    {r : Deck B I (TwoFee.gate F w H)}

variable {ν : J → Measure ℝ} [∀ j, IsProbabilityMeasure (ν j)]

def OnChords (h : History F w A n μ) (f : J → LocalEdge h.P)
    (b₀ : Fin 2 ↪ J) (ν : J → Measure ℝ) :=
  ∀ j, ν (b₀ j) = laws h f (b₀ j)

lemma OnChords.retain (v : OnChords h f b₀ ν) :
    (Measure.pi ν).map (fun p => p ∘ b₀) =
      volume.withDensity (both F A (f ∘ b₀)) := by
  exact Paper.marginal ν b₀.injective (d:=fun j => TwoFee.pulse F.base A (f (b₀ j)))
    (fun _ => pulse_m (count_pos h) _ _ _) (fun _ _ => pulse_fin _ _ _ _)
    (fun j => (v j).trans (laws_eq _))

/-- The other coordinates may even carry dummy probability laws, as on
the nonedges of the ambient complete graph. -/
lemma Realized.project (v : Realized h f b₀ r d (Y Z) p S U Z)
    (l : OnChords h f b₀ ν) (k₀ : Available F w A n) (hp : 0 ≤ H)
    (mc : Measurable (uncurry (cell r.b B Y U))) :
    Measure.pi ν S ≤ Paper.excess (deposit (r.ρ F w A n) p)
      (cost F w A n (Fintype.card I) μ * r.s.pair (cell r.b B Y U) Z (clocks p)) := by
  have mt : Measurable (fun p : J → ℝ => p ∘ b₀) :=
    Measurable.of_eval fun j => measurable_pi_apply _
  have mf : Measurable (fun y => cell r.b B Y U Z (r.s.allTimes (clocks p) y)) :=
    mc.comp (measurable_const.prodMk
      (r.s.allTimes_m.comp (measurable_const.prodMk measurable_id)))
  apply Paper.projection mt (both_m (h:=h) _) mf l.retain (r.deposit_fin)
  intro _ z m _
  obtain ⟨c,u,g,b,e⟩ := v z m
  have a := b.total k₀ hp
  rw [show (fun j => g (.inr j)) = f ∘ b₀ from funext e] at a
  rw [cell_on c]
  exact a

end
end CoulombR12.TwoSheet
