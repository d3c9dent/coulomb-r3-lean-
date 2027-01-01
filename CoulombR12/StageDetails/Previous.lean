import CoulombR12.Insertion.Reference
import CoulombR12.Insertion.Optional

/-! The actual previous-stage maximum, including the terminal case with no larger index. Bounds are uniform over the entire finite list. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.StageDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Coordinates Passages
open PinMoment (log_budget)
variable {n i j r : ℕ} {w : Coordinates.Range} {B : VlasovBackground}
    {N A a b α σ δ ε η K C g X P E M : ℝ} {p : LocalTestParams}

open Insertion

def previous (B : VlasovBackground) (w : Coordinates.Range) (ε : ℝ) (r i : ℕ) (N : ℝ) :=
  if i+1 < w.J then max (N^(initialPower B w ε r)) (N^(2*Scales.hi w r (i+1)))
  else N^(initialPower B w ε r)

theorem previous_eq (t : Scales.Tiny w ε) (idx : r ≤ w.g)
    (scale : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1) (nn : 1 ≤ N) (i : ℕ) :
    previous B w ε r i N = cap (powers t idx scale) (i+1) N := by
  have lo := Insertion.reference t idx scale nn (i+1)
  unfold previous
  by_cases h : i+1 < w.J
  · have eq : cap (powers t idx scale) (i+1) N = N^(2*Scales.hi w r (i+1)) := by
      rw [cap,level,dite_eq_left h]; rfl
    rw [ite_eq_left h,←eq,max_eq_right lo]
  rw [ite_eq_right h,cap,level,dite_eq_right h]
  change N^(initialPower B w ε r) = N^(100*((stages B w:ℝ)+1)*(ε+Scales.levels w (r+1)))
  rw [stages_eq,initialPower]
  congr 1;ring

theorem stage (t : Scales.Tiny w ε) (idx : r ≤ w.g)
    (scale : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1)
    (z : Bands (powers t idx scale) (Scales.params w r) A w.σ g N δ)
    (hi : i < w.J) (h : X ≤ 2*cap (powers t idx scale) (i+1) N) :
    X ≤ 2*previous B w ε r i N ∧
    2*previous B w ε r i N ≤ N^(Scales.lo w r i/100) ∧
    2*previous B w ε r i N ≤ N^((Scales.params w r).chi/1000) := by
  rw [previous_eq t idx scale z.nn.le]
  exact ⟨h,z.next i hi,z.top _ hi⟩

theorem uniform (t : Scales.Tiny w ε) (idx : r ≤ w.g)
    (scale : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1)
    (u : Graph.Settings) (dp : 0 < δ) (gp : 0 ≤ g) :
    ∀ᶠ n : ℕ in atTop, ∀ i < w.J,
      2*previous B w ε r i n ≤ (n:ℝ)^(Scales.lo w r i/100) ∧
      2*previous B w ε r i n ≤ (n:ℝ)^((Scales.params w r).chi/1000) := by
  filter_upwards [Insertion.levels t idx scale u dp gp] with n z i hi
  exact (stage t idx scale z hi le_rfl).2

end
end CoulombR12.StageDetails
