import CoulombR12.Pruning.Safe

/-! At launch the two marking rules give a matching. At a first stop its graph weights are strict peaks even in the presence of the boost. -/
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
variable {e' : LocalEdge P}

def IsSingle (B : VlasovBackground) (u : Settings) (P : GroupSystem n) :=
  ∀ e : LocalEdge P, marked B u.ψ e → ∀ f : LocalEdge P, e.Adj f → ¬marked B u.ψ f

theorem single (h : Initial.Launch F u P) : IsSingle F.base u P := by
  intro e tag f a y
  have em : mark (Initial.background F) n u.ψ (Start.snap P e.left) (Start.snap P e.right) := by
    rw [← h.count]; exact tag
  have fm : mark (Initial.background F) n u.ψ (Start.snap P f.left) (Start.snap P f.right) := by
    rw [← h.count]; exact y
  have rev := (Initial.flip_mark ..).mp em
  have rev' := (Initial.flip_mark ..).mp fm
  have ee : e.left < e.right := e.2.1
  have ff : f.left < f.right := f.2.1
  rcases a with ⟨d,b|b|b|b⟩
  · exact (h.only e.left e.right f.right ee.ne (by omega)
      (fun c => d (Subtype.ext (Prod.ext b c))) em).1 (b.symm ▸ fm)
  · exact (h.only e.left e.right f.left ee.ne (by omega) (by omega) em).1 (b.symm ▸ rev')
  · exact (h.only e.right e.left f.right ee.ne.symm (by omega) (by omega) rev).1 (b.symm ▸ fm)
  · exact (h.only e.right e.left f.left ee.ne.symm (by omega)
      (fun c => d (Subtype.ext (Prod.ext c b))) rev).1 (b.symm ▸ rev')

lemma factor_lower (B : VlasovBackground) (u : Settings) : 100*u.ψ < inflation B u.ψ := by
  unfold inflation
  have z : 0 ≤ (count B.T (cell B.T B.L0):ℝ) * u.ψ := by positivity [u.pp]
  linarith [u.pp]

theorem peak_lower (h : Graph.Setup P) (tag : marked B u.ψ e) :
    P.N^(inflation B u.ψ) ≤ Graph.total B u e P.t₁ := by
  rw [Graph.total,ite_eq_left tag,Graph.budget]
  exact le_div_self (Real.rpow_nonneg P.hN.le _) (h.pos e) (min_le_left ..)

theorem peak_upper (h : Graph.Setup P) (b : Before B P u.Tbar u.A u.ψ u.ε Λ)
    (room : 0 ≤ min u.κ (10*u.a)) (lone : IsSingle B u P)
    (tag : marked B u.ψ e) (adj : e.Adj e') :
    Graph.total B u e' P.t₁ ≤ P.N^(100*u.ψ) := by
  rw [Graph.total,ite_eq_right (lone _ tag _ adj),raised,boost]
  apply max_le
  · rw [h.real_end]
    exact (b.marked_bound tag).2 _ adj
  apply (min_le_left ..).trans
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [h.n₃])
  have nn : 0 ≤ toll P.N e'.initialScale u.κ u.a := by
    unfold toll
    split
    · exact room.trans (min_le_left ..)
    exact room.trans (min_le_right ..)
  linarith [u.pp]


end
end CoulombR12.Pruning
