import CoulombR12.Successive.Projection

/-! A prescribed deletion has a path inside the restored specification. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Successive
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent child : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
variable (r₁ : Realizes F w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ t₀ U Y₀ P)
    (r₂ : Realizes F w cal₀ A Λ β d M ε D Z k b i q₀ m o v₂ t₀ U Y₀ Q)
variable (pr : Proper q₀.order)

variable {J₁ : H.coe.Subgraph} {start : J₁.verts}
    {del : Option (Sym2 J₁.verts)} {r₀ : Order H}
open Reduction (Ended)

lemma walk_inside (g : G.IsTree) (J : H.coe.Subgraph)
    (ys : List (Sym2 H.verts)) (r : G ⊓ J.spanningCoe = restoreBridges J.spanningCoe ys)
    (m : J.Adj x y) : (G ⊓ J.spanningCoe).Reachable x y := by
  have a : J.spanningCoe.deleteEdges {e | e ∈ ys} ≤ G :=
    (survive ..).trans (r.symm.le.trans inf_le_left)
  have b := g.2.anti a
  rw [r]
  exact ((restoreBridges_isAcyclic_and_reachable _ _ b).2 _ _).mpr
    (show J.spanningCoe.Adj x y from m).reachable

lemma propagate (pr : Priority G root parent child tags weak)
    (off : ∀ e ∈ tags, ∀ y ∈ e, y ∉ J₁.verts)
    (no : ∀ e ∈ weak, e ∉ J₁.edgeSet)
    (i : x ∈ left G root tags weak) (m : (G ⊓ J₁.spanningCoe).Reachable x y) :
    y ∈ left G root tags weak := by
  rw [reachable_iff_reflTransGen] at m
  induction m with
  | refl => exact i
  | @tail x y _ l h =>
    have u : J₁.Adj x y := l.2
    by_contra p
    rcases pr.boundary h p l.1 with ⟨z,_,j,_⟩|j
    · exact off _ j _ (Sym2.mem_mk_left ..) u.snd_mem
    exact no _ j u

lemma deleted_middle
    (g : Ordering.Result w B A k i hn hc (.specified J₁ start del) q₀)
    (s : Ordering.SeedInfo w B A β k hn hc J₁ del)
    (e : q₀.order.π.middle = some s(x,y)) :
    J₁.Adj x y ∧ (q₀.tree ⊓ J₁.spanningCoe).Reachable x y := by
  rw [g.choice,Coordinates.Range.Given] at e
  obtain ⟨l,p,q⟩ := Option.map_eq_some_iff.mp e
  have inside : J₁.Adj x y := by
    have c := s.pr l p
    induction l using Sym2.inductionOn with
    | _ a b =>
      change s(a.val,b.val) = s(x,y) at q
      rcases Sym2.eq_iff.mp q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact c
      exact Adj.symm (G:=J₁.spanningCoe) c
  obtain ⟨_,_,_,_,_,eq,_⟩ := g.info
  exact ⟨inside,walk_inside g.tree J₁ _ eq inside⟩

end
end CoulombR12.Successive
