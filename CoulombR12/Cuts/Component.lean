import CoulombR12.Cuts.Discard

/-! Restoration on a connected retained set, allowing arbitrary initial histories off that set. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Cuts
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

open Restoration (Close Bridges)
variable {p : Scales.Tiny w ε}
    (v₀ : Uniform p F cal₀ A Λ M K d D Z (exponent A) k n)
    (h : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (h' : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc')
    (f : Response.Record w F.base A M K d Z k b r hn hc q t ρ U Y₀ o)
    (g : Response.Record w F.base A M K d Z k b r hn hc' q t ρ U Y₀ o)


include v₀ h h' f g in
theorem component (hm : 1 ≤ M) (sm : Small w cal₀ M D Z k b n)
    (vp : Scales.maximum w ≤ v) (cc : 0 ≤ C)
    (l : 0 < q₁) (u : q₁ ≤ 1)
    (cost : Limit w cal₀ A (Restore.finalCost w F.base Z k b (4*C) C₀) n)
    (rt : Route H V x J₀)
    (ret : Retained (h.twin h') F.base A (q.scene r t ρ U Y₀) V q₁)
    (close : Close P Q J₀ (q.scene r t ρ U Y₀) (C*boxScaleP0 n v))
    (hs : s ∈ common P Q) (zero : err P Q x s ≤ C₀*budget A n v q₁) :
    keeps P Q V (diameter A n v q₁) := by
  let a := Restore.assemble v₀ h h' f g V
  have b₀ := side a v₀.thresh (fun j m z => ⟨(f.dist j m).mpr z,(g.dist j m).mpr z⟩) ret l
  have xp := (boxScaleP0_pos (d:=v) (h.twin h').l.positive).le.trans
    (start (A:=A) l u cost.n₁)
  have crossing : Bridges P Q (q.scene r t ρ U Y₀) J₀ ((4*C)*budget A n v q₁) := by
    rw [mul_assoc]
    apply Restore.uncast (fun _ _ m => Restore.visible v₀.reg.bar h f _ (rt.sub m))
    exact fun i j e z => (close i j e z).trans
      (mul_le_mul_of_nonneg_left (start l u cost.n₁) cc)
  have result := a.diameter p v₀.data.scale hm sm b₀ rt xp (cost.total vp l u r)
    (by positivity : 0 ≤ 4*C) crossing hs zero
  exact fun y hy t ht => (result y hy t ht).trans (cost.result vp l)

end
end CoulombR12.Cuts
