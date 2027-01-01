import CoulombR12.Response.Shape
import CoulombR12.Insertion.Incident

/-! Uniform numerical room for every slot in the two-copy comparison. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Response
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
    {U : Set (Sym2 (Fin n))} {Y : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open Insertion (powers constant Extra)
structure Margin (p : Scales.Tiny w ε) (cal : Calibration B) (A : Graph.Settings)
    (M D : ℝ) (n r : ℕ) (idx : r ≤ w.g) (scale : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1) : Prop where
  bands : Bands (powers p idx scale) (Scales.params w r) A.A w.σ (2*w.g:ℕ) n (toll w.J)
  added : Extra w cal A r (toll w.J) n
  stop : Room ((n:ℝ)^((Scales.params w r).chi/1000)) ((n:ℝ)^((Scales.params w r).chi/500))
    (flat (constant cal M))
    (lateFee (Scales.params w r) (constant cal M) w.α w.σ A.A ε (100*D) n) (toll w.J)

theorem margins (p : Scales.Tiny w ε) (cal : Calibration B) (fine : w.p.nu < A.ψ/10^8)
    (hm : 1 ≤ M) (dp : 0 < D) (scale : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin (w.g+1), Margin p cal A M D n i (Nat.le_of_lt_succ i.isLt) scale := by
  have e : 2*ε ≤ w.α/2 := by linarith [p.1,p.2.2,min_le_left w.α w.σ]
  apply eventually_all.mpr
  intro i
  have h := Nat.le_of_lt_succ i.isLt
  filter_upwards [Insertion.levels p h scale A (toll_pos w.J)
    (Nat.cast_nonneg (α:=ℝ) (2*w.g)),Insertion.optional cal fine i (toll_pos w.J),
    tendsto_natCast_atTop_atTop.eventually (final_room (Insertion.constant_nn cal hm)
      (Scales.limit w i) e A.ap.le (show 0 ≤ 100*D by positivity) (toll_pos w.J))]
    with n x y z
  exact ⟨x,y,z⟩

lemma epsilon (p : Scales.Tiny w ε) : 2*ε ≤ w.p.nu := by
  have h := Scales.coordpowers p (show 0 ≤ w.g by omega)
    (z:=0) (by simpa using Scales.unit w) (show 0 < w.J from w.active)
  have a := Scales.reserve w
  have t := (Scales.bounds w 0 0).2.1
  have v : 0 < Scales.levels w 1 := Scales.pos w 1
  have g : (0:ℝ) ≤ w.g := by positivity
  have y := mul_nonneg g (show 0 ≤ Scales.maximum w from
    ((Scales.bounds w 0 0).1.trans t).le)
  simp only [Nat.cast_zero, Nat.zero_add] at h
  change Scales.lo w 0 0 < Scales.maximum w at t
  linarith only [p.1,v,y,h,t,a,mul_nonneg g p.1.le,mul_nonneg g v.le]

end
end CoulombR12.Response
