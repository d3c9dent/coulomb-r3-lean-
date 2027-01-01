import CoulombR12.Successive.Protected

/-! The growth stopping rule keeps all previously unintegrated prescribed endpoints together. -/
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

def Exterior (tags weak : Set (Sym2 H.verts)) : Coordinates.Range.Mode H → Prop
  | .plain => True
  | .specified J _ opt =>
    opt = none ∨ ∀ e ∈ tags ∪ weak, e ∉ J.edgeSet

lemma grow (p : Ordering.SeedInfo w B A β k hn hc J₁ del) (tiny : w.p.nu < A.ψ/10^8)
    (s : Graph.Setup P) (m : H.coe.Adj x y) (e : x ∈ J₁.verts)
    (tag : Marks.marked B A.ψ (labels hn hc s(x.val,y.val))) :
    s(x,y) ∈ J₁.edgeSet := by
  obtain ⟨I,η,h,a⟩ := p.done
  have t := transfer_seed J₁ w.ha a
  have heavy : P.N^η < Graph.total B A (labels hn hc s(x.val,y.val)) P.t₁ :=
    (Real.rpow_lt_rpow_of_exponent_lt (by linarith [s.n₃] : 1 < P.N)
      (by linarith only [tiny,h,A.pp,Pruning.factor_lower B A] :
        η < Graph.inflation B A.ψ)).trans_le (Pruning.peak_lower s tag)
  exact by_contra fun z => t.2.1 _ (.inl ⟨x,e,y,m,z,heavy,rfl⟩)

include r₁ in
lemma safe (tiny : w.p.nu < A.ψ/10^8)
    (order : Priority q₀.tree root parent child tags weak)
    (mk : ∀ e ∈ tags, embedEdge H e ∈ U ∧ e ∈ q₀.tree.edgeSet)
    (ext : Exterior tags weak m) : middleSafe q₀ (left q₀.tree root tags weak) := by
  intro x a y b
  obtain ⟨hn,hc,t,h,g,c,_,f⟩ := r₁
  cases m with
  | plain =>
    rw [g.choice,Coordinates.Range.Given] at b
    contradiction
  | specified J o opt =>
    rcases ext with e|e
    · rw [g.choice,Coordinates.Range.Given,e] at b
      contradiction
    have p : Ordering.SeedInfo w F.base A β k hn hc J opt := c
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

end
end CoulombR12.Successive
