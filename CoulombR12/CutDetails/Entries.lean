import CoulombR12.CutDetails.Cycle

/-! Separate the cut weight threshold from the smaller internal omission threshold. -/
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
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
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

variable (g : Duo w cal A Λ M K d D Z η k b c T V)
include g

lemma book {I : Finset (Sym2 H.verts)} {l : List (Move H.verts)} {u t : ℕ}
    (a : 0 ≤ Y) (h : keeps P Q V Y) (m : H.Adj x y)
    (b₀ : Boundary T B A c V L) (i : x ∈ V)
    (small : ¬Light T B A H (exponent A) s(x,y))
    (f : Book c.L c.R (Ordering.price w B A k c.slot H c.forest T.size T.l.one) I u l t)
    (f' : Book c.L c.R (Ordering.price w B A k c.slot H c.forest T.size T.r.one) I u l t)
    (mem : s(x,y) ∈ covered l) (timed : Timed H c.forest l c.req.sync) (t₁ : t ≤ w.J) :
    mild P Q x.val y.val η (band w c.slot) Y := by
  obtain ⟨j,hj,v,hv,mv,E,d₀,d₁⟩ := Restoration.read_book f f' mem
  have jl := hj.trans_le t₁
  have b₁ := (Scales.greatest w c.slot j).trans g.large
  have hη := w.hβ.trans (w.hβγ.trans g.small)
  have n₀ := g.hn1.le
  have n₁ : 1 ≤ P.N := T.l.size.symm ▸ n₀
  have n₂ : 1 ≤ Q.N := T.r.size.symm ▸ n₀
  cases v with
  | weak e =>
    have eq : s(x,y) = e := Finset.mem_singleton.mp mv
    subst e
    have a₀ : -Scales.lo w c.slot j ≤ η := by linarith [(Scales.bounds w c.slot j).1]
    exact g.light m a ⟨(le_trans d₀ (Real.rpow_le_rpow_of_exponent_le n₁ a₀)),
      (le_trans d₁ (Real.rpow_le_rpow_of_exponent_le n₂ a₀))⟩
  | ordinary e r =>
    have eq : s(x,y) = e := Finset.mem_singleton.mp mv
    subst e
    exact g.light m a ⟨(d₀.1.trans (Real.rpow_le_rpow_of_exponent_le n₁ b₁)),
      (d₁.1.trans (Real.rpow_le_rpow_of_exponent_le n₂ b₁))⟩
  | group W =>
    obtain ⟨C,l,sp,k₀⟩ := d₀ _ mv
    obtain ⟨C',l',s',_⟩ := d₁ _ mv
    have eq := circuit_unique g.legal.ac l.mem l.loop sp l'.mem l'.loop s'
    subst C'
    exact cycle g m a h b₀ small i j jl l l' sp k₀ (timed W hv _ mv C l.loop l.mem sp)

lemma cheap (a : 0 ≤ Y) (h : keeps P Q V Y)
    (b₀ : Boundary T B A c V L) (i : x ∈ V) (m : H.Adj x y)
    (no : y ∈ V → ¬Live c x y) :
    expense P Q x.val y.val (unitCost η (band w c.slot) Y n + L) := by
  have p : 0 ≤ unitCost η (band w c.slot) Y n := Restoration.unit_nn _ _ a n
  have lo (q : expense P Q x.val y.val L) : expense P Q x.val y.val
      (unitCost η (band w c.slot) Y n + L) :=
    fun _ s _ t => (q _ s _ t).trans (le_add_of_nonneg_left p)
  have hi (q : mild P Q x.val y.val η (band w c.slot) Y) : expense P Q x.val y.val
      (unitCost η (band w c.slot) Y n + L) :=
    fun _ s _ t => (q _ s _ t).trans (le_add_of_nonneg_right b₀.side.nn)
  by_cases small : Light T B A H (exponent A) s(x,y)
  · exact lo (b₀.light x y m small)
  by_cases f : c.forest.Adj x y
  · by_cases j : y ∈ V
    · exact hi (g.minor a h i j f (no j) b₀.side.pin)
    rcases b₀.side.boundary x i y j f with s|⟨_,s⟩
    · exact (small s).elim
    exact lo s
  have u := Restoration.deleted_bill (c:=c) (j₁:=s(x,y)) m f
  have l := g.legal.erased.len
  rcases Finset.mem_union.mp u with o|r
  · exact hi (book g a h m b₀ i small g.acc.outer g.acc'.outer o g.legal.conv.outTime
      ((Nat.le_add_right ..).trans l))
  rcases Finset.mem_union.mp r with r|j
  · have mid : c.π.middle = some s(x,y) := by simpa using r
    by_cases j : y ∈ V
    · exact hi (g.prescribed a (h x i) (h y j) m mid)
    exact (b₀.side.outside x i y j mid).elim (fun l => (small l).elim) lo
  exact hi (book g a h m b₀ i small g.acc.inner g.acc'.inner j g.legal.conv.inTime l)


end
end CoulombR12.CutDetails
