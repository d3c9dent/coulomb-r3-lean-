import CoulombR12.Ordering.Assets

/-! The actual first stop provides all forest and batch inputs. Sizes are uniform over the chosen slot and selected support. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Ordering
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph Angles Individual Extraction
open CoulombR3.Section3 CoulombR3.Section2.Particles Sync
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
open CoulombR3.Section3.PinMoment (edge)
open Coordinates Coordinates.Replay Coordinates.Tree
open Coordinates.Range (Order forest_eq Mode Given Branch eight)
variable {n g k i j m l : ℕ} {N T D Z d a t b₀ c₀ α β ψ ε η L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {cal : Calibration B} {Λ : Finset ℝ}
    {F : FlowData a T} {x₀ : Section4.Marginal.Free n} {w₀ : Monitor.Targets}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {π : Plan H.verts} {M₀ : SimpleGraph H.verts} {z : H.verts → H.verts}
    {r₀ : H.verts → ℝ} {S : Set (Sym2 (Fin n))} {F₀ : SimpleGraph H.verts}
    {J : H.coe.Subgraph} {c : Order H} {X : List (Sym2 H.verts)}
    {Y : List (Sym2 J.verts)} {P₀ : List (Sym2 H.verts)}
    {zi : J.verts → J.verts} {o : J.verts} {p : Option (Sym2 J.verts)}
attribute [local instance high] Replay.liveEq

theorem assets (tests : Pruning.Tests w b₀ k) (hi : i ≤ w.g)
    (entry : Monitor.Entry F w A b₀ x₀.val)
    (h : Monitor.Stopped F w A D Z Λ w₀ hn hc x₀)
    (delta : w.δ' ≤ w.p.deltaStar) (term : Graph.Terminal w D Z n)
    (small : Pruning.SmallTrees w D Z k n)
    (room : 0 ≤ min A.κ (10*A.a)) (tiny : w.p.nu < A.ψ/10^8)
    (sel : Extraction.selected w F.base A ε D Z P.t₁ hn (labels hn hc) H) :
    Assets w F.base A b₀ k i H hn hc := by
  obtain ⟨_,X,rfl,_,rk,_⟩ := sel
  have lone := Pruning.single (entry.clear P P.t₁ h.orbit).launch
  have setup : Graph.Setup P := ⟨h.setup.h0,h.setup.n₃⟩
  have peak := Pruning.peaks setup h.past.tests room lone w i X.1.sub hn hc
  have mt := peak_matching Pruning.sub peak
  have tr := Pruning.trees h delta term small
  have safe := Pruning.safe h
  have red := Pruning.proposition_reduce tests hi setup h.past.tests room lone tiny tr safe rk
  exact ⟨tests,hi,X.2,⟨by linarith [setup.n₃],w.hd.trans w.hd',w.hu,Pruning.sub,mt,
    Pruning.small_rank X _ rk,fun _ hj => tests.size i hi _ (Pruning.valid w hj),
    Pruning.profile tests hi setup tiny tr safe X.1.sub⟩,peak,
    fun e he => Pruning.heavy setup tiny i e he,X,rfl,red⟩

end
end CoulombR12.Ordering
