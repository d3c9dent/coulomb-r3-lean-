import CoulombR12.Interior.Reflection

/-! Keep the observed coordinate on every mark, with its deterministic change of sign. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Interior
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Coordinates.Replay
open PinMoment (edge common pin)
open Passages.Angles (Calibration)
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out Orientation Away Related Fits
  datum truth cell_near buffer)
open Restoration (err distE dy dw activeTime)
open Successive (Down Priority part sectionTree Kept Proper)
open Volume (paired tagged Realizes)
open SimpleGraph (edgeSet_mono Adj Reachable Walk isBridge_iff isAcyclic_iff_forall_adj_isBridge
  deleteEdges_adj)
variable {n k b i : ℕ} {a σ D Z d M C₀ ε β v : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {Λ : Finset ℝ} {F : FlowData a σ} {cal : Calibration F.base}
    {H : Full n} {o : Bool} {a₀ : Specification.Route w H} {x y z root : H.verts}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {V W : Set H.verts} {q : Branch H} {α : Orientation q}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {j : Ed a₀.q} {J₁ : Set PhasePoint} {L : Volume.Shell a₀.q}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
attribute [local instance high] Replay.liveEq

open Measured (Data)
variable {γ : Orientation a₀.q}

def oriented (a₀ : Specification.Route w H) (γ : Orientation a₀.q) (P : GroupSystem n)
    (v₁ : Times a₀.q) : Phases (Ed a₀.q) × PhasePoint :=
  let c := scene a₀.q a₀.i v₁ 0 a₀.F a₀.S
  (datum γ ∅ v₁ c P,history P (c.L.anchor a₀.origin) a₀.origin)

variable (d₁ : Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
    a₀.turn a₀.origin ∅ L v₁ y₁ P hn hc)
include d₁

lemma orient (γ : Orientation a₀.q) :
    Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S
      γ a₀.origin ∅ L v₁ (oriented a₀ γ P v₁) P hn hc := by
  refine ⟨d₁.real,fun _ m => (Set.notMem_empty _ m).elim,⟨rfl,fun _ _ => rfl,?_⟩,
    d₁.shell,d₁.band,d₁.initial⟩
  intro j l
  have no : j.val ∉ a₀.q.order.R.edgeSet := fun m => l (d₁.real.kept j m)
  simp [oriented,datum,no]

lemma signed (tag : tagged a₀.F a₀.q j) :
    switch a₀ γ j (v₁ j,y₁.1 j) = (v₁ j,(oriented a₀ γ P v₁).1 j) := by
  obtain ⟨i,eq,h⟩ := a₀.kept _ tag
  have e : i = j := TreeVolume.label_injective _ eq
  subst i
  have same : Successive.atEdge γ ∅ v₁ (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S) j =
      Successive.atEdge a₀.turn ∅ v₁ (scene a₀.q a₀.i v₁ 0 a₀.F a₀.S) j := by
    unfold Successive.atEdge
    split
    next p =>
      have a : s(γ.child j,γ.father j) = s(a₀.turn.child j,a₀.turn.father j) :=
        (γ.names j).symm.trans (a₀.turn.names j)
      rcases Sym2.eq_iff.mp a with ⟨a,_⟩|⟨a,b⟩
      · rw [a]
      have m : j.val ∈ a₀.q.order.R.edgeSet := p.1
      rw [a₀.turn.names] at m
      rw [a]
      exact (d₁.real.pay.1.tree.same m).symm
    rfl
  rw [d₁.rel.kept j (not_not.mp h)]
  simp only [oriented,Successive.datum_eq,same]
  rcases Sym2.eq_iff.mp ((γ.names j).symm.trans (a₀.turn.names j)) with ⟨a,b⟩|⟨a,b⟩
  · rw [switch,ite_eq_left a,a,b]
    rfl
  have ne : γ.child j ≠ a₀.turn.child j := a.trans_ne (fun e => a₀.turn.ne j (congrArg Subtype.val e.symm))
  rw [switch,ite_eq_right ne,a,b,TreeVolume.reverse P (a₀.turn.child j)]
  rfl

end
end CoulombR12.Interior
