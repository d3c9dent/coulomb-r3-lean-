import CoulombR12.Centres.Charges

/-! Choice of graph strength before the particle cutoff. All path lengths and all R12 height stages use the same strength. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Centres
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {u : LocalEdge P} {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior Diagonal
variable {R : Rules (Fin n)} {J : Family (Fin n)} {i j₀ : Fin n}
    {p : (⊤ : SimpleGraph (Fin n)).Walk i j₀}
variable {ζ W L : ℝ} {U : Finset (Sym2 (Fin n))}

theorem ep (p : Scales.Tiny w ε) : ε ≤ 1 :=
  (show ε ≤ w.p.nu by linarith [Response.epsilon p,p.1]).trans (Scales.unit w)

lemma exponent_le (tiny : w.p.nu < A.ψ/10^8) (low : inflation B A.ψ ≤ 1) (r : ℕ) :
    Response.exponent B w r ≤ 1 := by
  have l : Scales.levels w (r+1) ≤ w.p.nu :=
    ((Scales.mono w).antitone (Nat.zero_le _)).trans_eq (Scales.start w)
  have v := mul_lt_mul_of_pos_left (l.trans_lt tiny) (by positivity : 0 < (Pruning.cells B:ℝ)+1)
  change 100*((Pruning.cells B:ℝ)+1)*(100*A.ψ) ≤ 1 at low
  unfold Response.exponent
  linarith only [v,low]

structure Rates (w : Coordinates.Range) (D : Calibration B) (c ε L W a N : ℝ) : Prop where
  fact : Factorials ⌈c*Real.log N⌉₊ w.R a c W (uniformC D) L N ε
  count : (freeCost W)^2*(1+overhead ⌈c*Real.log N⌉₊ w.R (uniformC D) (massC D) W) ≤ N^ε
  big : 2 ≤ N^ε

theorem factor (p : Scales.Tiny w ε) (D : Calibration B) (k : Secant B w L)
    (dp : 0 < D₀) (wp : 0 < W) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a, 0 < a → a ≤ a₀ →
      ∀ᶠ n : ℕ in atTop, Rates w D D₀ ε L W a n := by
  obtain ⟨a₀,m,b⟩ := choose_strength wp (zero_lt_one.trans_le k.one) dp p.1 (ep p) w.R (uniformC D)
  refine ⟨a₀,m,?_⟩
  intro a u v
  have q : 1 ≤ freeCost W := by unfold freeCost; linarith
  apply (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
  filter_upwards [b a u v,log_overhead w.R (uniformC D) (mass_pos D).le wp.le q p.1 dp,
    (tendsto_rpow_atTop p.1).eventually (eventually_ge_atTop 2)] with N f h g
  exact ⟨f,h,g⟩

end
end CoulombR12.Centres
