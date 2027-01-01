import CoulombR12.PinEstimates.Theorem

/-! All nonpaired forest edges in the two histories. Agreement is required only on the chosen forest subset. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.PinIntegrals
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 PinEstimates
open CoulombR3.Section1 CoulombR3.Section3 SimpleGraph
open Passages Angles Individual Graph Extraction Dates Sync
open FirstEquality (Gaps)
variable {n k b q : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P : GroupSystem n} {u : Settings} {r : Coordinates.Range}
    {Λ : Finset ℝ} {d M Z c C ε W : ℝ} {e : Sym2 (Fin n)}
    {hn : 3 ≤ n} {H I : Full n} {f : Sym2 (Fin n) → LocalEdge P}
    {a₀ s₀ : ℕ → ℝ} {J : Pins.Request n} {τ : Pins.Times n}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open Moments Marks
open CoulombR3.Section2.Particles
open Reduction.Blocks (embedEdge)
open CoulombR3.Section3.PinMoment (common pin both charge regularAt touching edge synchronized pathIntegral)
variable {Q : GroupSystem n} {l : ℕ} {J' : Pins.Request n}
    {a b' K : ℝ} {C₁ : ℝ} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {L : Finset (Sym2 H.verts)} {i : Sym2 H.verts}
    {cal : Calibration B}

def kernel (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (hc' : Q.cls = fun _ => 0)
    (j : Sym2 (Fin n)) (t : ℝ) :=
  PinMoment.sec (labels hn hc j) (labels hn hc' j) t

def matchingSet (B : VlasovBackground) (u : Settings) (p : LocalTestParams)
    (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (F : Set (Sym2 (Fin n))) :=
  {j ∈ F | Isolated B (labels hn hc j) u.ε ∧ P.N^(-p.chi) ≤ angle (labels hn hc j)}

theorem matching (x : Lane cal u r Λ d M l P) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (F : Set (Sym2 (Fin n))) :
    ∀ e ∈ matchingSet B u (Scales.params r l) hn hc F,
      ∀ f ∈ matchingSet B u (Scales.params r l) hn hc F, f ∉ touching e := by
  intro e he f hf adj
  obtain ⟨i,j,k,a,b,rfl,rfl,ne⟩ := (Finset.mem_filter.mp adj).2
  exact x.matching _ he.2 _ hf.2 (Reduction.Blocks.shared hn hc a b ne)

def Forest (cal : Calibration B) (u : Settings) (r : Coordinates.Range)
    (l : ℕ) (M : ℝ) (H : Full n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (hc' : Q.cls = fun _ => 0) (J J' : Pins.Request n) (τ : Pins.Times n) :=
  let p := Scales.params r l
  let k := kernel hn hc hc'
  ∀ F ⊆ H.edgeSet,
    (∀ j ∈ F, ¬block B u r J.slot (labels hn hc j) ∧ ¬block B u r J'.slot (labels hn hc' j)) →
    matchingSet B u p hn hc F = matchingSet B u p hn hc' F →
    let S := matchingSet B u p hn hc F
    (∀ e ∈ S, ∀ f ∈ S, f ∉ touching e) ∧
    (∀ e ∈ F \ S, (∫ t in common P Q, |t - max (τ e) 0| * k e t) ≤ (n:ℝ)^(-p.chi/2)) ∧
    (∀ e ∈ S,
               let z := max (τ e) 0
               let W := common P Q ∩ {t | |t-z| ≤ (n:ℝ)^(-p.nu)/8}
               (∫ t in common P Q, |t-z| * k e t) ≤ 4*Moments.constant cal M ∧
               (∫ t in common P Q \ W, |t-z| * k e t) ≤ (n:ℝ)^(-p.nu) ∧
               ∑ f ∈ touching e, (∫ t in W, k f t) ≤ 4*(n:ℝ)^(-10*p.chi))

end
end CoulombR12.PinIntegrals
