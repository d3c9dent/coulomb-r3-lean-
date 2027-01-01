import CoulombR12.PrefixCuts.Projection

/-! A specified subtree fixed during exterior cuts protects the deleted middle edge. This is automatic in plain mode. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PrefixCuts
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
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
variable {cal₀ : Calibration B} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent child : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open Cuts (exponent)
open Successive
open PrefixVolume (Presented)
open FixedCoordinates (Prepared)
set_option maxRecDepth 4096

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ t'₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
variable (r₁ : Presented w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ t₀ U Y₀ P)
    (r₂ : Presented w cal₀ A Λ β d M ε D Z k b i q₀ m o v₂ t'₀ U Y₀ Q)


variable (a₁ : Related α root use v₁ (scene q₀ i v₁ t₀ U Y₀) (boxScaleP0 n v) P y₁)
    (a₂ : Related α root use v₂ (scene q₀ i v₂ t'₀ U Y₀) (boxScaleP0 n v) Q y₂)

variable {β₁ : ℝ}

include r₁ in
lemma safe (permit : Ordering.Permit w B A β₁ k hn hc m) (tiny : w.p.nu < A.ψ/10^8)
    (order : Priority q₀.tree root parent child tags weak)
    (mk : ∀ e ∈ tags, embedEdge H e ∈ U ∧ e ∈ q₀.tree.edgeSet)
    (ext : Exterior tags weak m) : middleSafe q₀ (left q₀.tree root tags weak) := by
  intro x a y b
  obtain ⟨_,_,t,h,g,_,f⟩ := r₁
  cases m with
  | plain =>
    rw [g.choice,Coordinates.Range.Given] at b
    contradiction
  | specified J o opt =>
    rcases ext with e|e
    · rw [g.choice,Coordinates.Range.Given,e] at b
      contradiction
    have p : Ordering.SeedInfo w B A β₁ k hn hc J opt := permit
    obtain ⟨_,connected⟩ := deleted_middle g p b
    apply propagate order _ (fun _ d => e _ (.inr d)) a connected
    intro l j v w₀ z
    induction l using Sym2.inductionOn with
    | _ u v' =>
      obtain ⟨tag,l⟩ := mk s(u,v') j
      have adj : H.coe.Adj u v' := order.sub l
      have m := (f.dist s(u.val,v'.val) adj).mpr tag
      apply e _ (.inl j)
      rcases Sym2.mem_iff.mp w₀ with rfl|rfl
      · exact grow p tiny h.data.setup adj z m
      rw [Sym2.eq_swap]
      exact grow p tiny h.data.setup adj.symm z (by rwa [Sym2.eq_swap])

variable {S : Set (Ed q₀)}

include r₁ in
lemma projection (permit : Ordering.Permit w B A β₁ k hn hc m) (tiny : w.p.nu < A.ψ/10^8)
    (r : Remaining α U root m j₁ S v C₀ v₁ v₂ y₁ y₂) :
    Projection q₀ U root (α.father j₁) (α.child j₁) (list q₀ U S) (low q₀ U S) v₁ v₂ y₁ y₂ v C₀ := by
  have step := down r.away j₁
  have a : s(α.father j₁,α.child j₁) ∈ list q₀ U S :=
    ⟨j₁,r.current,(α.names j₁).trans Sym2.eq_swap,r.tag⟩
  have l : ∀ e ∈ list q₀ U S, embedEdge H e ∈ U ∧ e ∈ q₀.tree.edgeSet := by
    rintro _ ⟨j,_,rfl,p⟩
    exact ⟨p,j.property⟩
  have w₁ (x y : H.verts) := ordered (x:=x) (y:=y) r.away r.order
  refine ⟨r.home,step,a,l,w₁,?_,r.base,?_,?_⟩
  · intro j h
    exact ⟨j,by_contra fun k => h (congrArg Prod.fst (r.fixed j k)),rfl,r.times j h⟩
  · intro j h
    exact congrArg Prod.snd (r.fixed j (mt (member j).mpr h))
  intro e
  exact safe r₁ permit tiny ⟨r₁.span.2.2,r₁.span.2.1,step,e,a,w₁⟩ l r.scope

end
end CoulombR12.PrefixCuts
