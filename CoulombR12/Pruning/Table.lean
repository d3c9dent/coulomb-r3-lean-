import CoulombR12.Outer.Compatibility
import CoulombR12.Scales.Floor

/-! One finite family of tests, a single scale floor, and every stage of the R12 gap hierarchy. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Pruning
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph Angles Individual Dates Extraction Sync Moments
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.FirstEquality (boundAt Gaps)
open CoulombR3.Section2.Reduction.Blocks (embedEdge)
open CoulombR3.Section3.PinMoment (edge)
open CoulombR3.Section4.Marginal (Free)
variable {n g k i j m l b₀ : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {j₀ : Sym2 (Fin n)} {J : Pins.Request n} {τ : Pins.Times n}
    {F : FlowData a T} {x₀ : Free n} {w₀ : Monitor.Targets}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels

def slots (r : Coordinates.Range) :=
  (Finset.range (r.g+2)).image (Scales.levels r)

theorem slot_data (r : Coordinates.Range) (pos : 0 < d)
    (small : d < Scales.levels r (r.g+1)/100000) : Dates.Slots r (slots r) d := by
  refine ⟨?_,fun i hi => Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩,
    Scales.slots r pos small⟩
  intro x m
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
  exact Scales.pos r i

theorem pick_slots (r : Coordinates.Range) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, Dates.Slots r (slots r) d := by
  have h : 0 < Scales.levels r (r.g+1)/100000 := by positivity [Scales.pos r (r.g+1)]
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)]
    with d dp small
  exact slot_data r dp small

structure Tests (r : Coordinates.Range) (b : ℝ) (k : ℕ) : Prop where
  pos : 0 < b
  floor : Scales.Floor r b
  size : ∀ i ≤ r.g, ∀ j < r.J, Sync.size r.g (Scales.hi r i j) ≤ k
  upper : ∀ i ≤ r.g, ∀ j < r.J, Scales.hi r i j < r.p.lam/10

theorem tests (r : Coordinates.Range) : ∃ b k, Tests r b k := by
  obtain ⟨b,p,f,k,v⟩ := Scales.tests r
  exact ⟨b,k,p,f,fun i hi j hj => (v i hi j hj).2.2.2.2.2.1,
    fun i hi j hj => (v i hi j hj).2.2.2.2.1⟩

def cells (B : VlasovBackground) := count B.T (cell B.T B.L0)

theorem charge (tiny : r.p.nu < u.ψ/10^8) (low : inflation B u.ψ ≤ 1) :
    ((cells B:ℝ)+1)*r.p.nu ≤ 1 := by
  have v := mul_lt_mul_of_pos_left tiny (by positivity : 0 < (cells B:ℝ)+1)
  change 100*((cells B:ℝ)+1)*(100*u.ψ) ≤ 1 at low
  linarith only [v,low]

theorem transfer (tiny : r.p.nu < u.ψ/10^8) (low : inflation B u.ψ ≤ 1)
    (tol : Scales.Tiny r ε) (hl : l ≤ r.g) (hj : j < r.J) :
    10^7*((cells B:ℝ)+1)*((r.g:ℝ)+1)*(ε+Scales.levels r (l+1)) < Scales.lo r l j/1000 :=
  Scales.coordpowers tol hl (charge tiny low) hj


end
end CoulombR12.Pruning
