import CoulombR12.Extraction.Gap

/-! A mark outside the paired class is fast and has a small secondary peak. This uses the closed stopping tests only at the selected level. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Extraction
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.FirstEquality (boundAt Gaps)
variable {n g k i j m : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {I H : Full n}
    {X : Pins.Graphs n} {a₀ s₀ : ℕ → ℝ}
    {E : Sym2 (Fin n) → Set ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Sync.size

variable (h : Stage B u r D Z t hn f) (ex : Exclusions B u t d f E)
    (chosen : H ∈ Pins.underlying (pool r B u ε D Z t hn f I s₀))

open Angles
variable {cal : Calibration B} {Λ : Finset ℝ}

lemma slow_height (ap : cal.Applies e) (np : 0 < P.N) (tiny : cal.theta^2 ≤ P.N^ν)
    (low : e.initialScale ≤ P.N ^ (-(1/3:ℝ)+ν)) :
    primary e ≤ P.N ^ (4*ν) := by
  obtain ⟨F,q,_,_,_,_,_,v,_⟩ := ap
  have qp : 0 < e.initialScale := q ▸ F.hQ
  have z := F.deflection v
  rw [F.peak_eq,q] at z
  refine z.trans ((mul_le_mul tiny (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (le_of_lt (show 0 < e.initialScale from q ▸ F.hQ)) low 3) np.le)
    (by positivity) (Real.rpow_nonneg np.le _)).trans_eq ?_)
  rw [←Real.rpow_natCast,←Real.rpow_mul np.le,←mul_assoc,←Real.rpow_add_one np.ne',
    ←Real.rpow_add np]
  congr 1
  push_cast
  ring

structure Separate (B : VlasovBackground) (u : Settings) (ν : ℝ) (e : LocalEdge P) : Prop where
  tag : marked B u.ψ e
  height : P.N ^ (4*ν) < primary e
  speed : P.N ^ (-(1/3:ℝ)+ν) < e.initialScale
  tail : secondary e (cell B.T B.L0) ≤ P.N ^ (-3*ν/2)

theorem separate {j : Sym2 (Fin n)}
    (support : ∀ v ∈ Λ, 0 < v) (hit : Scales.levels r i ∈ Λ)
    (h : Before B P u.Tbar u.A u.ψ u.ε Λ)
    (jum : Jump cal Λ u.ψ P.N) (tiny : cal.theta^2 ≤ P.N^(Scales.levels r i))
    (ap : cal.Applies (f j)) (a : Gap B u r f H i)
    (m : j ∈ H.edgeSet) (tag : marked B u.ψ (f j))
    (u' : ¬block B u r i (f j)) :
    Separate B u (Scales.levels r i) (f j) := by
  have p := support _ hit
  have hi := (a _ m tag).resolve_left (fun x => u' ⟨tag,x⟩)
  have nn : 1 ≤ P.N := by linarith [h.three]
  exact ⟨tag,hi,lt_of_not_ge (fun l => hi.not_ge (slow_height ap P.hN tiny l)),
    h.marked_cap tag ap jum hit
      ((Real.rpow_le_rpow_of_exponent_le nn (by linarith : 2*Scales.levels r i ≤ 4*Scales.levels r i)).trans_lt hi)⟩

end
end CoulombR12.Extraction
