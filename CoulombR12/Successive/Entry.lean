import CoulombR12.Successive.Retained
import CoulombR12.Successive.Price

/-! Transfer once to the marked parent using the last fixed incoming pin. -/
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

open Cuts (exponent)
open Restoration (edge_cross Bridges)
variable {t' : Pins.Times n} {ρ' : H.verts → ℝ} {p : Scales.Tiny w ε}
    (v₀ : Uniform p F cal₀ A Λ M K d D Z (exponent A) k n)
    (h : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc)
    (h' : Response.Sample F w cal₀ A Λ β d M ε D Z H hn hc')
    (f : Response.Record w F.base A M K d Z k b r hn hc q t ρ U Y₀ o)
    (g : Response.Record w F.base A M K d Z k b r hn hc' q t' ρ' U Y₀ o)
    (pr : Priority G root parent child tags weak)

variable (sd : SectionData (h.twin h') F.base A G (q.scene r t ρ U Y₀) (q.scene r t' ρ' U Y₀)
      tags weak (left G root tags weak) (C*boxScaleP0 n v))

/-- The case of an absolute parent uses only its own measurement. The other case
compares the previously fixed variables on the component of the root. -/
def Starts (P Q : GroupSystem n) (root : H.verts) (N v C₀ : ℝ) :=
  ∃ s ∈ common P Q, err P Q root s ≤ C₀*boxScaleP0 N v

structure Cut (T : Twin P Q) (B : VlasovBackground) (A : Graph.Settings)
    (G : SimpleGraph H.verts) (c c' : Scene H) (tags weak : Set (Sym2 H.verts))
    (root parent child : H.verts) (v C C₀ : ℝ) : Prop where
  step : Down G root parent child
  first : Starts P Q root n v C₀
  lower : parent ≠ root → Priority G root parent child tags weak ∧
    SectionData T B A G c c' tags weak (left G root tags weak) (C*boxScaleP0 n v)

def pinFee (C C₀ : ℝ) := 1+C+C₀
def swing (w : Coordinates.Range) (B : VlasovBackground) (C C₀ : ℝ) :=
  Real.exp (Restore.rate B) * (pinFee C C₀ + factor w)
def freeze (w : Coordinates.Range) (B : VlasovBackground) (C C₀ : ℝ) :=
  (swing w B C C₀ + factor w) * Real.exp (Restore.rate B)

variable (cut : Cut (h.twin h') F.base A G (q.scene r t ρ U Y₀) (q.scene r t' ρ' U Y₀)
       tags weak root parent child v C C₀)
    (cap : Cuts.Limit w cal₀ A (Restore.finalCost w F.base Z k b C C₀) n)
    (sc : Budget w A n v q₁)

include v₀ f g cut cap sc in
lemma enter (hm : 1 ≤ M) (sm : Small w cal₀ M D Z k b n) (cc : 0 ≤ C) (cp : 0 ≤ C₀) :
    ∃ t ∈ common P Q, err P Q parent t ≤ pinFee C C₀ * cost A n v q₁ := by
  obtain ⟨s,hs,x⟩ := cut.first
  by_cases a : parent = root
  · refine ⟨s,hs,?_⟩
    rw [a]
    exact x.trans (mul_le_mul (by unfold pinFee; linarith only [cc]) sc.start
      (boxScaleP0_pos (h.twin h').l.positive).le (by unfold pinFee; positivity))
  obtain ⟨order,sec⟩ := cut.lower a
  have b := retained v₀ h h' f g order sec hm sm sc.min cc cp cap hs x
  obtain ⟨z,hz,k,fixed⟩ := order.entrance
  obtain ⟨ht,d,_⟩ := sec.fixed z parent k.1 fixed
  refine ⟨_,ht,(edge_cross P Q z parent _).trans ?_⟩
  have x₁ := (b z hz _ ht).trans sc.diameter
  have y := d.trans (mul_le_mul_of_nonneg_left sc.start cc)
  apply (add_le_add x₁ y).trans
  unfold pinFee
  linarith only [mul_nonneg cp sc.positive.le]

end
end CoulombR12.Successive
