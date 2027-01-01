import CoulombR12.Successive.Priority

/-! Marked neighbours and weak cuts are cheap in each history separately. -/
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

variable {G : SimpleGraph H.verts} {root parent child a₁ a₂ : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

variable {i₀ j₀ k₀ : Fin n}
open Cuts (exponent)
lemma room (h : ExteriorBounds.Regime w cal A) : 0 ≤ min A.κ (10*A.a) :=
  ((Restore.last_pos w 0).le.trans (Restore.last_lt w 0).le).trans h.room

lemma incident (h : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (r₀ : ExteriorBounds.Regime w cal₀ A)
    (a : i₀ ≠ j₀) (b : j₀ ≠ k₀) (c : i₀ ≠ k₀)
    (m : Marks.marked F.base A.ψ (labels hn hc s(i₀,j₀))) :
    Graph.total F.base A (labels hn hc s(j₀,k₀)) P.t₁ ≤ P.N^exponent A := by
  refine Pruning.peak_upper (u:=A) (e':=labels hn hc s(j₀,k₀)) h.data.setup h.data.test (room r₀) (ExteriorBounds.single h) m ?_
  exact shared hn hc a b (fun e => (Sym2.eq_iff.mp e).elim (fun d => a d.1.symm) (fun d => c d.2.symm))

lemma weak_cost (h : Dates.Ready cal A w.p Λ d M P) (r₀ : ExteriorBounds.Regime w cal A)
    (e₀ : Graph.enlarged B A e P.t₁) : Graph.total B A e P.t₁ ≤ P.N^exponent A := by
  have a := e₀.2
  rw [Graph.total,ite_eq_right e₀.1] at a ⊢
  apply (Graph.boosted a).1.trans
  have z : 0 ≤ Graph.toll P.N e.initialScale A.κ A.a := by
    unfold Graph.toll
    split
    · exact (room r₀).trans (min_le_left ..)
    exact (room r₀).trans (min_le_right ..)
  exact Real.rpow_le_rpow_of_exponent_le h.jump.one ((neg_nonpos.mpr z).trans (Cuts.ep A).le)

def Changed (B : VlasovBackground) (A : Graph.Settings) (H : Full n)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (weak : Set (Sym2 H.verts)) :=
  ∀ j ∈ weak, Graph.enlarged B A (edge H hn hc j) P.t₁

def Marked (B : VlasovBackground) (A : Graph.Settings) (H : Full n)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (tags : Set (Sym2 H.verts)) :=
  ∀ j ∈ tags, Marks.marked B A.ψ (edge H hn hc j)

lemma boundary_cost (h : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (r₀ : ExteriorBounds.Regime w cal₀ A)
    (pr : Priority G root parent child tags weak)
    (mk : Marked F.base A H hn hc tags) (ch : Changed F.base A H hn hc weak)
    (i : x ∈ left G root tags weak) (j : y ∉ left G root tags weak) (m : G.Adj x y) :
    Ordering.cost F.base A H hn hc s(x,y) ≤ P.N^exponent A := by
  rcases pr.boundary i j m with ⟨z,f,t,d⟩|e
  · have ne : z.val ≠ x.val := by
      intro eq
      have r := d.2.trans f.2
      rw [show z = x from Subtype.ext eq] at r
      exact lt_irrefl _ r
    have v : Marks.marked F.base A.ψ (labels hn hc s(z.val,y.val)) := by
      rw [Sym2.eq_swap]
      exact mk s(y,z) t
    have b := incident (i₀:=z.val) (j₀:=y.val) (k₀:=x.val) h r₀
      (fun r => f.1.ne (Subtype.ext r.symm)) (fun r => m.ne (Subtype.ext r.symm)) ne v
    rw [show s(y.val,x.val) = s(x.val,y.val) from Sym2.eq_swap] at b
    exact b
  exact weak_cost (e:=edge H hn hc s(x,y)) h.data r₀ (ch s(x,y) e)

end
end CoulombR12.Successive
