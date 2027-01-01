import CoulombR12.Lag.Physical

/-! Quantile separation on the entire graph, including marks. The width estimate holds without the height cutoff. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTimes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
open scoped Interval RealInnerProductSpace
open Passages Marks Graph Angles Individual Dates Sync
open CoulombR3.Section3 CoulombR3.Section2.Particles
open Moments (clock spread spread_pos quart)
variable {n g k R : ℕ} {N D Z d a t b c α β ψ ε ν L K M γ C δ : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {u : Settings}
    {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {G : SimpleGraph (Fin n)} {i : Sym2 (Fin n)}

attribute [local irreducible] Sync.size
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem mono (h : Graph.Setup P) (B : VlasovBackground) (u : Settings) (e : LocalEdge P) : Monotone (clock B u e) := by
  intro x y a
  by_cases tag : marked B u.ψ e
  · simp only [clock,ite_eq_left tag]
    exact mul_le_mul_of_nonneg_left a B.hT.le
  simp only [clock,ite_eq_right tag]
  exact (h.omega B u e).mono P.t₁ a

theorem separated (h : Graph.Setup P) (B : VlasovBackground) (u : Settings)
    (f : Sym2 (Fin n) → LocalEdge P) (C : Finset (Sym2 (Fin n))) (cnt : 3 ≤ C.card) :
    let q := clock B u ∘ f
    let hC : C.Nonempty := Finset.card_pos.mp (by omega)
    ∃ e ∈ C, ∃ j ∈ C, e ≠ j ∧
      ((∀ x ∈ quantileInterval q e (1/10) (1/5), ∀ y ∈ quantileInterval q j (1/2) (3/5),
        cycleSpan q C hC / 3 ≤ y - x) ∨
       (∀ x ∈ quantileInterval q e (4/5) (9/10), ∀ y ∈ quantileInterval q j (2/5) (1/2),
        cycleSpan q C hC / 3 ≤ x - y)) :=
  lemma_2_10_span_edges (clock B u ∘ f) (fun _ => mono h B u _) C cnt

theorem width (u : Settings) (h : Graph.Setup P) (app : cal.Applies e) :
    duration e ≤ 2*spread cal u * Real.log P.N^2 * quart B u e := by
  obtain ⟨F,q,f,c,y,t,_,_,v⟩ := app
  have g := h
  have eq : Dates.mass B u e = P.totalWeight e.left e.right B.T u.A :=
    P.pulseWeightMeasure_real_univ _ _ F.h0 F.hsim F.hsep B.hT u.tp u.ap g.n₃ (F.law.st.trans_eq t)
  have b : F.qFactor = cal.qf := by unfold Profile.qFactor Calibration.qf; rw [y]
  have z := F.weightMeasure_density_upper B.hT u.tp u.ap g.n₃ (F.law.st.trans_eq t) v
  dsimp only at z
  rw [←eq,f,c,y,b] at z
  rw [mul_assoc (2:ℝ) (spread cal u),←width_eq F q]
  exact (g.omega B u e).width (show 0 < spread cal u*Real.log P.N^2 by
    positivity [spread_pos cal u,log_pos_of_three_le g.n₃]) F.h_pos z

theorem central (h : Graph.Setup P) (u : Settings)
    (fee : Fees cal M d P.N) (x : Peak cal d e) :
    Outer.decile B u e ⊆ band e M := by
  have law := h.omega B u e
  have s := (Peak.tails h fee x u).2
  have t : (band e M)ᶜ = {x | M * duration e < |x - centre e|} := by
    ext x; simp [band]
  rw [t] at s
  intro x hx
  have z := law.central (s.trans_lt (by unfold Dates.mass Dates.physical; linarith [law.pos])) hx
  change |x-centre e| ≤ M*duration e
  rw [abs_le]
  exact ⟨by linarith [z.1],by linarith [z.2]⟩

end
end CoulombR12.CycleTimes
