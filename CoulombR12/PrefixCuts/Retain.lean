import CoulombR12.PrefixCuts.Section

/-! Uniform control on the retained vertices after the extra cuts. -/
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

open Restoration (edge_cross Bridges)
variable {t' : Pins.Times n} {ρ' : H.verts → ℝ} {p : Scales.Tiny w ε}
    (v₀ : BridgeEstimates.Bounds p cal₀ A Λ β M K d D Z (exponent A) k n)
    (h : Prepared w cal₀ A Λ β d M ε D Z r H hn hc)
    (h' : Prepared w cal₀ A Λ β d M ε D Z r H hn hc')
    (f : Response.Record w B A M K d Z k b r hn hc q t ρ U Y₀ o)
    (g : Response.Record w B A M K d Z k b r hn hc' q t' ρ' U Y₀ o)
    (pr : Priority G root parent child tags weak)

variable (sd : RetainedData (h.twin h') B A G (q.scene r t ρ U Y₀) (q.scene r t' ρ' U Y₀)
      tags weak (left G root tags weak) parent (C*boxScaleP0 n v))

include v₀ f g pr sd in
theorem retained (hm : 1 ≤ M) (sm : Small w cal₀ M D Z k b n) (vp : Scales.maximum w ≤ v)
    (cc : 0 ≤ C) (cp : 0 ≤ C₀)
    (cost : Cuts.Limit w cal₀ A (Restore.finalCost w B Z k b C C₀) n)
    (hs : s ∈ common P Q) (start : err P Q root s ≤ C₀*boxScaleP0 n v) :
    keeps P Q (left G root tags weak) (Cuts.diameter A n v 1) := by
  let V := left G root tags weak
  let c := q.scene r t ρ U Y₀
  have a := BridgeEstimates.compare_on v₀ h h' f g (recorded pr sd)
  have z : Marked B A H hn hc tags := tags_left f pr sd
  have z' : Marked B A H hn hc' tags := by
    intro e he
    have e₀ := sd.tagged e he
    exact (g.dist _ (embedded (edges_iff.mpr (edgeSet_mono pr.sub e₀.2)))).mpr e₀.1
  have bd : Cuts.Retained (h.twin h') B A c V 1 := by
    refine ⟨fun x i y j m => (sd.fixed _ i _ (.inl j) (sd.span m)
      (pr.untouched i j (sd.span m))).2.2 m,?_,sd.guard⟩
    intro x i y j m
    exact Or.inl ⟨boundary_cost h v₀.reg pr z sd.raised i j (sd.span m),
      boundary_cost h' v₀.reg pr z' sd.raised' i j (sd.span m)⟩
  have side := Cuts.side a v₀.thresh
    (fun j m p => ⟨(f.dist j m).mpr p,(g.dist j m).mpr p⟩) bd zero_lt_one
  have lo : boxScaleP0 n v ≤ Cuts.budget A n v 1 := Cuts.start zero_lt_one le_rfl cost.n₁
  have xp := (boxScaleP0_pos (d:=v) (h.twin h').l.positive).le.trans lo
  have cross : Bridges P Q c (sectionTree G V) (C*Cuts.budget A n v 1) := by
    intro i j e n₀
    have q : ¬c.R.Adj i j := fun m => n₀ (a.legal.sub m)
    have u := (sd.fixed i e.2.1 j (.inl e.2.2) e.1 (pr.untouched e.2.1 e.2.2 e.1)).2.1
    change distE P Q i j (activeTime c i j) ≤ _ at u
    rw [activeTime,ite_eq_right q] at u
    exact u.trans (mul_le_mul_of_nonneg_left lo cc)
  have y := a.diameter p v₀.data.scale hm sm side (route pr.sub root _) xp
    (cost.total vp zero_lt_one le_rfl r) cc cross hs (start.trans (mul_le_mul_of_nonneg_left lo cp))
  exact fun i hi t ht => (y i hi t ht).trans (cost.result vp zero_lt_one)

end
end CoulombR12.PrefixCuts
