import CoulombR12.VelocityPath.Velocity

/-! The data needed on each live measurement and the diameter of its ordinary velocity fibre. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.VelocityVolume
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

open Interior
open Measured (Data Ready anchor times points)
open Seeds (internal graphOf)
open Restoration (linkAt no_repeat)
variable {r C : ℝ} {l : ℕ}
open scoped CoulombR12.Volume
open Volume (laws)
open FirstEquality (power power_plus power_le)
open Seeds (Inner read)
open VelocityPath (Smooth Last factor)
variable {p : PhasePoint} {g g' : Ed a₀.q → RoughPin} {z₁ z₂ : PhasePoint}
    {J₀ : ℕ} {R Y : ℝ≥0∞} {ρ θ h : ℝ}
    (r₀ : Ready F w cal A Λ d M ε D Z v C₀ k b n J₁) (pr : Proper a₀.q.order)
    (cut : a₀.cut = none) (width : 2 ≤ C₀)
    (hx : x ∈ a₀.J.verts) (hy : y ∈ a₀.J.verts) (last : Last a₀ x y z j l)
    (small : boxScaleP0 n v ≤ r) (off : marks a₀ = ∅)


def Shape (F : FlowData a σ) (w : Coordinates.Range) (cal : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z v : ℝ) (k b : ℕ)
    (J₁ : Set PhasePoint) (a₀ : Specification.Route w H) (o : Bool) (L : Volume.Shell a₀.q)
    (x y : H.verts) (r : ℝ) (p : PhasePoint) (g : Ed a₀.q → RoughPin) (z : PhasePoint) :=
  ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (f : Ed a₀.q → RoughPin),
    Data F w cal A Λ β d M ε D Z v k b a₀.i J₁ a₀.q a₀.mode o 0 a₀.F a₀.S a₀.turn
      a₀.origin ∅ L (times f) (points f z) P hn hc ∧
    (∀ j ∈ internal a₀, f j = g j) ∧ p ∈ closedBall (history P 0 x) (boxScaleP0 n v) ∧
    ‖history P 0 x‖ ≤ TreeVolume.spanR F.base w.β ∧
    (∀ u ∈ a₀.J.verts, Smooth F w P u.val r) ∧
    dist (history P 0 x) (history P 0 y) ≤ VelocityPath.radius F w*r

variable (s₁ : Shape F w cal A Λ β d M ε D Z v k b J₁ a₀ o L x y r p g z₁)
    (s₂ : Shape F w cal A Λ β d M ε D Z v k b J₁ a₀ o L x y r p g' z₂)

include s₁ in
lemma actual : Live F w cal A Λ β d M ε D Z v k b J₁ a₀ o L x p g z₁ := by
  obtain ⟨P,h,c,f,a,t,o,_⟩ := s₁
  exact ⟨P,h,c,f,a,t,o⟩

include off in
lemma plain (u : j ∈ internal a₀) : ¬tagged a₀.F a₀.q j :=
  fun q => Finset.notMem_empty _ (off ▸ (show j ∈ marks a₀ from Finset.mem_filter.mpr ⟨u,q⟩))

include s₁ r₀ in
lemma position : p ∈ closedBall (0:PhasePoint) (TreeVolume.spanR F.base w.β + 1) := by
  obtain ⟨P,h,c,f,a,t,o,b,_⟩ := s₁
  have l : boxScaleP0 n v ≤ 1 := by
    rw [boxScaleP0,←Real.rpow_add (zero_lt_one.trans_le r₀.limit.n₁)]
    exact Real.rpow_le_one_of_one_le_of_nonpos r₀.limit.n₁ (by linarith [r₀.hi])
  rw [mem_closedBall_zero_iff,add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    ((by rw [←dist_eq_norm];exact mem_closedBall.mp o : ‖p-history P 0 x‖ ≤ boxScaleP0 n v).trans l) b)

include s₁ s₂ r₀ pr small last hy off in
theorem spread (agree : ∀ i, i ≠ j → g i = g' i) (time : (g j).1 = (g' j).1) :
    dist (g j).2.2 (g' j).2.2 ≤ factor F w l * r := by
  obtain ⟨P,h,c,f,a,t,p₁,_,u,h₁⟩ := s₁
  obtain ⟨Q,h',c',f',a',t',p₂,_,u',h₂⟩ := s₂
  have eq (i) (m : i ∈ internal a₀) (n : i ≠ j) : f i = f' i :=
    (t _ m).trans ((agree i n).trans (t' _ m).symm)
  have tt : ∀ i ∈ internal a₀, times f i = times f' i := by
    intro i m
    by_cases d : i = j
    · subst i;unfold times;rw [t j m,t' j m];exact time
    exact congrArg Prod.fst (eq i m d)
  rw [←t j last.1,←t' j last.1]
  change dist ((points f z₁).1 j).2 ((points f' z₂).1 j).2 ≤ _
  refine VelocityPath.velocity (P:=P) (Q:=Q) (y₁:=points f z₁) (y₂:=points f' z₂)
    (v₁:=times f) (v₂:=times f') (j:=j) (x:=x) (y:=y) (z:=z) (a₀:=a₀)
    (o:=o) (L:=L) (hc:=c) (hc':=c') (r:=r) (p:=p)
    r₀ pr a a' u u' tt ?_ small last hy p₁ p₂ h₁ h₂ (plain off last.1)
  intro i m d
  change (f i).2 = (f' i).2
  exact congrArg Prod.snd (eq i m d)

end
end CoulombR12.VelocityVolume
