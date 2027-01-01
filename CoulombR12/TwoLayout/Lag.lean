import CoulombR12.TwoLayout.Aside
import CoulombR3.Section3.JoinedLag

/-! Both dates come from a single stitch, and the fundamental-cycle lag is retained. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoLayout
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TreeVolume Restoration
open Spread Anchor
open TwoChords
open TwoChords.Paper (Slots clocks realPhase deposit)
open TwoChords.Residence (thick)
open TwoFee
open TwoIntegral (History Scales Supported)
open CoulombR12.Tree (μ₀ μ₁)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
open TwoChords.CoreGraph
open TwoSheet
open TwoIntegral (Integrand rest mem_rest viewed allFree)
variable {n k : ℕ} {a σ E H d μ M Q R δ t ℓ : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {G B D : SimpleGraph V} {x y i j : V} {e : Sym2 V}
    {u : V → Fin n} {L : V → ℝ → PhasePoint}
    {p : I → RoughPin} {φ : Fin 2 → ℝ} {h : History F w A n μ}
    {b : Deck B I E} {Z : V → PhasePoint} {τ : Sym2 V → ℝ}

open Specification (Route Seat Core twig)
open VelocityTest (name code)
open TwoWeights (eligible Pick select)
variable {U : Full n} {r : Route w U}
    {p₀ : Seat r} {c : Pick r} {m : Mount r}

def endpoints (c : Pick r) : Paper.Choices r := fun i => tips (c i)

lemma channels (c : Pick r) : Paper.Channels r (endpoints c) := by
  refine ⟨fun i => link (c i),?_⟩
  intro i j eq
  exact c.injective (Subtype.ext ((code_link (c i)).symm.trans (eq.trans (code_link (c j)))))

lemma union (p₀ : Seat r) (c : Pick r) :
    graph p₀ c = Paper.raised (twig r.q r.J) (endpoints c) := by
  apply SimpleGraph.edgeFinset_inj.mp
  rw [(positions p₀ c).full,((channels c).extra.slots (actualLayout p₀)).full]
  rfl

lemma original (p₀ : Seat r) (c : Pick r) : graph p₀ c ≤ r.J.coe :=
  (union p₀ c).le.trans (channels c).le

lemma span_tree (p₀ : Seat r) (c : Pick r) : twig r.q r.J ≤ graph p₀ c := by
  rw [union]
  exact Paper.sub_raised _ _

def cycle (c : Pick r) (i : Fin 2) := ringOf r.twigs (arc (c i))

lemma actual (p₀ : Seat r) (c : Pick r) (i : Fin 2) :
    loopSet (graph p₀ c) (cycle c i) := by
  rw [union]
  exact (channels c).extra.loop r.twigs i

def chosen (c : Pick r) (z : TwoWeights.omitted r → ℝ) := z ∘ select c

lemma times (p₀ : Seat r) (c : Pick r) (z : TwoWeights.omitted r → ℝ)
    (t : TreeVolume.Times r.q) {p : Core r.q r.J → RoughPin}
    (e : ∀ i, clocks p i = t i.val) (j : Core r.q r.J ⊕ Fin 2) :
    localTime r (Specification.stitch r.q (t,z)) ((positions p₀ c).edge j) =
      Sum.elim (clocks p) (chosen c z) j := by
  cases j with
  | inl i =>
    change localTime r _ ((actualLayout p₀).edge i) = clocks p i
    rw [localTime,comp_apply,name_local,e]
    exact congrFun (Specification.project_stitch r.q t z) i.val
  | inr i =>
    change Specification.stitch r.q (t,z) (side r (tips (c i))) = z (select c i)
    rw [code_link,Specification.stitch,dite_eq_right (show (c i).val ∉ Set.range (label r.q) from (select c i).property)]
    rfl

lemma lag (p₀ : Seat r) (c : Pick r) (z : TwoWeights.omitted r → ℝ)
    (t : TreeVolume.Times r.q) {p : Core r.q r.J → RoughPin}
    (e : ∀ i, clocks p i = t i.val)
    (g : ℓ ≤ spread r (Specification.stitch r.q (t,z)) (tips (c 0))) :
    Wide (cycle c 0) ((positions p₀ c).allTimes (clocks p) (chosen c z)) ℓ :=
  (positions p₀ c).wide (actual p₀ c 0)
    (fun i => (times p₀ c z t e (.inl i)).symm)
    (fun i => (times p₀ c z t e (.inr i)).symm) g

end
end CoulombR12.TwoLayout
