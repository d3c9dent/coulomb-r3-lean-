import CoulombR12.TwoSheet.Product
import CoulombR12.TwoSheet.Joint
import CoulombR3.Section3.ConfirmProjection

/-! Projection of a joint event against the physical normalized time laws. -/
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

def laws (h : History F w A n μ) (f : J → LocalEdge h.P) (j : J) : Measure ℝ :=
  ENNReal.ofReal ((PairKernel.mass F.base A (f j))⁻¹) •
    (f j).omega F.base.T A.Tbar A.A

def omitted (h : History F w A n μ) (f : J → LocalEdge h.P) :=
  Measure.pi (laws h f)

def positive (h : History F w A n μ) (f : J → LocalEdge h.P) :=
  ∀ j, 0 < PairKernel.mass F.base A (f j)

lemma laws_eq (j : J) : laws h f j = volume.withDensity (TwoFee.pulse F.base A (f j)) :=
  (pulse_law h.tr.orbit.physical (h.tr.first.mem.2.trans F.base.hT_le_one) _ _ _).symm

lemma positive.prob (v : positive h f) (j : J) : IsProbabilityMeasure (laws h f j) := by
  rw [laws_eq]
  exact ⟨pulse_unit h.tr.orbit.physical (h.tr.first.mem.2.trans F.base.hT_le_one) (v j)⟩

lemma count_pos (h : History F w A n μ) : 0 < (n:ℝ) := by
  exact_mod_cast (show 0 < n by have := h.hn;omega)

lemma both_m (l : Fin 2 → LocalEdge h.P) : Measurable (both F A l) :=
  Finset.measurable_prod _ fun j _ => (pulse_m (count_pos h) _ _ _).comp (measurable_pi_apply j)

lemma retain (v : positive h f) (b₀ : Fin 2 ↪ J) :
    (omitted h f).map (fun p => p ∘ b₀) =
      volume.withDensity (both F A (f ∘ b₀)) := by
  let : ∀ j, IsProbabilityMeasure (laws h f j) := v.prob
  exact Paper.marginal (laws h f) b₀.injective (d:=fun j => TwoFee.pulse F.base A (f (b₀ j)))
    (fun _ => pulse_m (count_pos h) _ _ _) (fun _ _ => pulse_fin _ _ _ _)
    (fun _ => laws_eq _)

/-- All omitted times are still present in S. Only the ordered pair is
passed to the joint support. No measurability of the original event is needed. -/
def Realized (h : History F w A n μ) (f : J → LocalEdge h.P) (b₀ : Fin 2 ↪ J)
    (r : Deck B I (TwoFee.gate F w H)) (d : ℝ) (L : V → ℝ → PhasePoint)
    (p : I → RoughPin) (S : Set (J → ℝ)) (U : Set (Joint V)) (Z : V → PhasePoint) :=
  ∀ z ∈ S, (Z,r.s.allTimes (clocks p) (z ∘ b₀)) ∈ U ∧
    ∃ (u : V → Fin n) (g : (I ⊕ Fin 2) → LocalEdge h.P),
      Witness h r d u L p (z ∘ b₀) g ∧ (∀ j, g (.inr j) = f (b₀ j))

lemma Realized.pay (v : Realized h f b₀ r d (Y Z) p S U Z)
    (l : positive h f) (k₀ : Available F w A n) (hp : 0 ≤ H)
    (mc : Measurable (uncurry (cell r.b B Y U))) :
    omitted h f S ≤ Paper.excess (deposit (r.ρ F w A n) p)
      (cost F w A n (Fintype.card I) μ * r.s.pair (cell r.b B Y U) Z (clocks p)) := by
  have mt : Measurable (fun p : J → ℝ => p ∘ b₀) :=
    Measurable.of_eval fun j => measurable_pi_apply _
  have mf : Measurable (fun y => cell r.b B Y U Z (r.s.allTimes (clocks p) y)) :=
    mc.comp (measurable_const.prodMk
      (r.s.allTimes_m.comp (measurable_const.prodMk measurable_id)))
  apply Paper.projection mt (both_m (h:=h) _) mf (retain l b₀) (r.deposit_fin)
  intro _ z m _
  obtain ⟨c,u,g,b,e⟩ := v z m
  have a := b.total k₀ hp
  rw [show (fun j => g (.inr j)) = f ∘ b₀ from funext e] at a
  rw [cell_on c]
  exact a

lemma Realized.span (v : Realized h f b₀ r d L p S U Z) (ne : S.Nonempty) :
    Paper.inSpan (Monitor.clock F) (clocks p) := by
  obtain ⟨z,c⟩ := ne
  obtain ⟨_,_,_,v,_⟩ := v z c
  exact v.span

end
end CoulombR12.TwoSheet
