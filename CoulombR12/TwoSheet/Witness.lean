import CoulombR12.TwoSheet.Deck

/-! The restriction for a complete history, including both dates and all tree translations. -/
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

variable {r : Deck B I (gate F w H)}
    {g : (I ⊕ Fin 2) → LocalEdge h.P}

def Signed (z b : PhasePoint) := z = b ∨ z = -b

lemma Signed.symm {z b : PhasePoint} (l : Signed z b) : Signed b z := by
  rcases l with rfl|rfl
  · exact .inl rfl
  exact .inr (neg_neg _).symm

/-- Individual tree representatives and both chord observations belong to
one stop. `moved` is only the signed tree relation, without any tests. -/
structure Witness (h : History F w A n μ) (r : Deck B I (gate F w H)) (d : ℝ)
    (u : V → Fin n) (L : V → ℝ → PhasePoint) (p : I → RoughPin) (φ : Fin 2 → ℝ)
    (g : (I ⊕ Fin 2) → LocalEdge h.P) : Prop where
  priced : r.priced n μ d
  inside : ∀ i, u i ∈ h.G.verts
  inj : Injective u
  paths : ∀ i, PairKernel.Admit a h.P H μ (u i) (L i)
  names : ∀ j, VelocityTest.name (g j) = s(u (r.x j),u (r.y j))
  reading : ∀ j, Reading h (g j) (Sum.elim (clocks p) φ j) (r.raw j) (r.q j)
  cover : ∀ j, Sum.elim (clocks p) φ j ∈ r.b.tag (r.s.edge j)
  floor : ∀ j, (n:ℝ)^(-(4*w.α)) ≤ PairKernel.mass F.base A (g (.inr j))
  moved : ∀ i, Signed (p i).2
    (L (r.x (.inl i)) (clocks p i) - L (r.y (.inl i)) (clocks p i))
  plain : ∀ i, r.restored i = false →
    let e := g (.inl i)
    Signed (p i).2 (castPin (clocks p i) (realPhase h.P e.left e.right (clocks p i)))

namespace Witness
variable (v : Witness h r d u L p φ g)
include v

lemma span : Paper.inSpan (Monitor.clock F) (clocks p) :=
  fun i => (v.reading (.inl i)).valid

lemma supported (hp : 0 ≤ H) :
    Supported h r.b B u L (r.s.allTimes (clocks p) φ) := by
  refine ⟨v.inside,v.inj,?_,?_,?_⟩
  · intro i
    refine ⟨(v.paths i).cont,?_⟩
    intro t m
    apply ((v.paths i).near t m).trans
    exact mul_le_mul_of_nonneg_right (by unfold TwoFee.gate;linarith [(boundsR F.base w.β).1])
      (by rw [h.count];unfold thick;positivity)
  · intro x y m
    obtain ⟨j,e⟩ := r.s.pick (show s(x,y) ∈ B.edgeFinset by simpa using m)
    refine ⟨g j,?_,(v.reading j).off,?_⟩
    · rw [v.names]
      exact congrArg (Sym2.map u) ((r.ends j).symm.trans e)
    rw [←e]
    exact (v.reading j).dyadic (r.scale_le v.priced _)
  intro e m
  obtain ⟨j,rfl⟩ := r.s.pick m
  rw [r.at_time]
  exact ⟨v.cover j,(v.reading j).valid,(v.reading j).date.2⟩

end Witness

end
end CoulombR12.TwoSheet
