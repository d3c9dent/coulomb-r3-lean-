import CoulombR12.BridgeEstimates.Assemble

/-! Compare the entire connected restoration and its force primitives at any admissible exponent. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.BridgeEstimates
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
open Restore
open FixedCoordinates (Prefix Prepared Measurements)
set_option maxRecDepth 4096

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

open Restoration (ReadSame read_root pin_from_rows)
variable {p : Scales.Tiny w ε}
    (v₀ : Bounds p cal₀ A Λ β M K d D Z η k n)
    (h : Prepared w cal₀ A Λ β d M ε D Z r H hn hc)
    (h' : Prepared w cal₀ A Λ β d M ε D Z r H hn hc')
    (f : Response.Record w B A M K d Z k b r hn hc q t ρ U Y₀ o)
    (g : Response.Record w B A M K d Z k b r hn hc' q t ρ U Y₀ o)

theorem at_time (bar : A.Tbar ≤ 1)
    (x₁ : Prepared w cal₀ A Λ β d M ε D Z r H hn hc)
    (f : Response.Record w B A M K d Z k b r hn hc q t ρ U Y₀ o)
    (i) (hi : i ∈ H.edgeSet) : -2 ≤ t i := by
  obtain ⟨J,τ,_,_,_,_,_,v,_,_,look⟩ := f.time.dates
  rcases look i hi with l|(l|l)
  case inr.inl => exact l.ge
  case inr.inr =>
    exact (show (-2:ℝ) ≤ -1 by norm_num).trans ((neg_le_neg ((min_le_left ..).trans bar)).trans l.1)
  rw [l]
  by_cases a : Extraction.block B A w J.slot (labels hn hc i)
  · rw [Dates.anchor v hi a]
    norm_num
  have b := (Dates.reading x₁.data v hi a).time
  exact (show (-2:ℝ) ≤ -1 by norm_num).trans ((neg_le_neg ((min_le_left ..).trans bar)).trans b.1)

include v₀ h h' f g

theorem compare_all (hm : 1 ≤ M) (sm : Small w cal₀ M D Z k b n)
    (lo : η ≤ v) (cc : 0 ≤ C) (sub : J₀ ≤ H.coe) (con : J₀.Connected)
    (root : q.z x = x) (read : ReadSame (q.scene r t ρ U Y₀) x P Q)
    (close : Close P Q J₀ (q.scene r t ρ U Y₀) (C*boxScaleP0 n v)) :
    Result w B Z v C k b r H P Q := by
  let c := q.scene r t ρ U Y₀
  let T := h.twin h'
  let a := combine v₀ h h' f g univ
  let X := boxScaleP0 n v
  have xp : 0 < X := boxScaleP0_pos T.l.positive
  have fixed := pin_from_rows read a.legal
  have crossing : Bridges P Q c J₀ ((4*C)*X) := by
    rw [mul_assoc]
    exact uncast (fun _ _ m => at_time v₀.reg.bar h f _ (sub m)) close
  have zero : err P Q x (c.L.anchor x) ≤ 0*X := by
    rw [zero_mul]
    exact (read_root read (a.legal.tree.root_iff.mpr root)).le
  have s : c.L.anchor x ∈ common P Q := by
    refine ⟨le_max_right ..,max_le ?_ T.ha⟩
    rw [a.legal.tree.root_time (a.legal.tree.root_iff.mpr root)]
    exact le_min (f.anchors h.data x root).2 (g.anchors h'.data x root).2
  have rt : Route H univ x J₀ := ⟨trivial,sub,fun _ _ _ => trivial,fun y _ => con x y⟩
  have side := whole T B A η fixed
  have scale := fit_box a.hn1.le a.large lo r
  have result := a.diameter p v₀.data.scale hm sm side rt xp.le scale
    (by positivity : 0 ≤ 4*C) crossing s zero
  refine ⟨fun i => result i trivial,?_⟩
  have y := mul_nonneg (final_pos w B Z k b
    (by positivity : 0 ≤ 4*C) (le_refl (0:ℝ))).le xp.le
  have u := (paid_bound p f.index v₀.data.scale a.large hm a.dp a.hn1 (sm r f.index).1 y side.nn).trans
    (fit_error a.hn1.le xp.le y (gap p f.index v₀.data.scale).1 scale)
  intro i s hs t ht
  exact (a.paid hm y result side (x:=i) trivial s hs t ht).trans u

end
end CoulombR12.BridgeEstimates
