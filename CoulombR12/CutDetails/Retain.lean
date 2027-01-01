import CoulombR12.CutDetails.Control

/-! The sharper comparison with actual priority cuts and the original bridge scale. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CutDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 Restore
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

open Restoration (dx kick_cont kick_le small_norm)
open PinMoment (pathIntegral)
variable {V : Set H.verts} {L : ℝ}

open Restoration (width width_nn Bridges count_trail linkAt no_repeat deleted_bill Close segment backwards
  edge_eq dv err_c phase_nn apart)
variable {X M₀ u₀ : ℝ} {J₀ : SimpleGraph H.verts}

open PinMoment (hν)
variable {E G H₀ R₁ : ℝ}

open Restoration (fraction)
variable {P₀ C₀ : ℝ}

open FixedCoordinates (Prepared)
open Cuts (exponent)
variable {q₁ : ℝ} {i₀ j₀ : Fin n}

variable {G : SimpleGraph H.verts} {root parent child : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open Successive (Marked Priority sectionTree left route)
open PrefixCuts (RetainedData)
open PrefixVolume (Presented)
open FixedCoordinates (Prepared)
set_option maxRecDepth 4096

open Restoration (edge_cross Bridges)
variable {t' : Pins.Times n} {ρ' : H.verts → ℝ} {p : Scales.Tiny w ε}
    (v₀ : BridgeEstimates.Bounds p cal₀ A Λ β M K d D Z (Scales.maximum w) k n)
    (h : Prepared w cal₀ A Λ β d M ε D Z r H hn hc)
    (h' : Prepared w cal₀ A Λ β d M ε D Z r H hn hc')
    (f : Response.Record w B A M K d Z k b r hn hc q t ρ U Y₀ o)
    (g : Response.Record w B A M K d Z k b r hn hc' q t' ρ' U Y₀ o)
    (pr : Priority G root parent child tags weak)

variable (sd : RetainedData (h.twin h') B A G (q.scene r t ρ U Y₀) (q.scene r t' ρ' U Y₀)
      tags weak (left G root tags weak) parent (C*boxScaleP0 n v))



include v₀ f g pr sd in
theorem retained (hm : 1 ≤ M) (sm : Small w cal₀ M D Z k b n) (w₀ : Room w B A n) (vp : Scales.maximum w ≤ v)
    (cc : 0 ≤ C) (cp : 0 ≤ C₀)
    (cost : Cuts.Limit w cal₀ A (Restore.finalCost w B Z k b C C₀) n)
    (hs : s ∈ common P Q) (start : err P Q root s ≤ C₀*boxScaleP0 n v) :
    Estimate w B A D Z v 1 C C₀ k b r P Q H (left G root tags weak) := by
  let V := left G root tags weak
  let c := q.scene r t ρ U Y₀
  have a := BridgeEstimates.compare_on v₀ h h' f g (PrefixCuts.recorded (q:=q) (r:=r) (t:=t) (t':=t') (ρ:=ρ) (ρ':=ρ') (U:=U) (Y₀:=Y₀) pr sd)
  have z : Successive.Marked B A H hn hc tags := by
    intro e he
    have e₀ := sd.tagged e he
    exact (f.dist _ (embedded (edges_iff.mpr (edgeSet_mono pr.sub e₀.2)))).mpr e₀.1
  have z' : Successive.Marked B A H hn hc' tags := by
    intro e he
    have e₀ := sd.tagged e he
    exact (g.dist _ (embedded (edges_iff.mpr (edgeSet_mono pr.sub e₀.2)))).mpr e₀.1
  have bd : Cuts.Retained (h.twin h') B A c V 1 := by
    refine ⟨fun x i y j m => (sd.fixed _ i _ (.inl j) (sd.span m)
      (pr.untouched i j (sd.span m))).2.2 m,?_,sd.guard⟩
    intro x i y j m
    exact Or.inl ⟨PrefixCuts.boundary_cost h v₀.reg pr z sd.raised i j (sd.span m),
      PrefixCuts.boundary_cost h' v₀.reg pr z' sd.raised' i j (sd.span m)⟩
  have side := boundary (c:=c) (V:=V) (q₁:=1) h h' zero_lt_one le_rfl a.inc
    (fun j m p => ⟨(f.dist j m).mpr p,(g.dist j m).mpr p⟩) bd
  have cross : Bridges P Q c (sectionTree G V) (C*boxScaleP0 n v) := by
    intro i j e n₀
    have q : ¬c.R.Adj i j := fun m => n₀ (a.legal.sub m)
    have u := (sd.fixed i e.2.1 j (.inl e.2.2) e.1 (pr.untouched e.2.1 e.2.2 e.1)).2.1
    change distE P Q i j (activeTime c i j) ≤ _ at u
    rw [activeTime,ite_eq_right q] at u
    exact u
  exact control (c:=c) (V:=V) (x:=root) (J₀:=sectionTree G V) (q₁:=1) a vp p v₀.data.scale hm sm zero_lt_one le_rfl w₀ cost side
    (route pr.sub root _) cc cp cross hs start

end
end CoulombR12.CutDetails
