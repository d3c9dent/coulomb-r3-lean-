import CoulombR12.Restore.Theorem

/-! A stopped marked pair has the required peak-height bound independently of its membership in the forest. -/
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
def exponent (A : Graph.Settings) := 100*A.ψ

lemma ep (A : Graph.Settings) : 0 < exponent A := mul_pos (by norm_num) A.pp

lemma height (a : Dates.Ready cal A w.p Λ d M P)
    (f : w.p.nu < A.ψ/10^8) (h : ExteriorBounds.Thresh cal w A n)
    (m : Marks.marked B A.ψ e) :
    primary e ≤ (n:ℝ)^(101*A.ψ) := by
  obtain ⟨F,q,_⟩ := a.cert e (a.marks _ m)
  have lb := cal.lower_bound A.ap A.tp a.setup.n₃ e (a.cert _ (a.marks _ m))
  rw [Angles.from_weight F q] at lb
  have eq : primary e = e.initialScale*F.Wscale := by
    have x : F.Dscale = primary e := by rw [F.peak_eq,q]; rfl
    rw [←x,F.Dscale_eq,q]
  rw [← a.size] at h ⊢
  have r := (mul_le_mul_of_nonneg_right h F.Wscale_pos.le).trans lb
  have y := (mul_le_mul_of_nonneg_left r (a.setup.pos e).le).trans (a.test.marked_bound m).1
  rw [mul_left_comm,←eq,Real.rpow_neg P.hN.le] at y
  refine ((inv_mul_le_iff₀ (Real.rpow_pos_of_pos P.hN w.p.chi)).mp y).trans ?_
  rw [← Real.rpow_add P.hN]
  apply Real.rpow_le_rpow_of_exponent_le a.jump.one
  unfold LocalTestParams.chi
  linarith [A.pp]

def impulse (cal : Calibration B) (A : Graph.Settings) (N q : ℝ) :=
  2*Restore.allowance cal N q (N^(101*A.ψ))

lemma amount (T : Twin P Q) (a : Dates.Ready cal A w.p Λ d M P)
    (b : Dates.Ready cal A w.p Λ d M Q)
    (f : w.p.nu < A.ψ/10^8) (h : ExteriorBounds.Thresh cal w A n)
    {i j : Fin n} (ne : i ≠ j) (p : 0 < q₁)
    (m : Marks.marked B A.ψ (Centres.l T s(i,j)))
    (m' : Marks.marked B A.ψ (Centres.rgt T s(i,j)))
    (l : q₁ ≤ (Centres.l T s(i,j)).initialScale)
    (l' : q₁ ≤ (Centres.rgt T s(i,j)).initialScale) :
    expense P Q i j (impulse cal A n q₁) :=
  fun _ s _ t => Restore.joint_fast T ne (a.cert _ (a.marks _ m)) (b.cert _ (b.marks _ m'))
    (by positivity) (height a f h m) (height b f h m') p l l' s t

end
end CoulombR12.Cuts
