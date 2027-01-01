import CoulombR12.CycleTimes.Span

/-! One test pair suffices to exclude marks on heavy cycles. The small-tree estimate is used only up to the prescribed size. -/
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

open Reduction.Blocks
attribute [local irreducible] graphNullity

variable (h : Span cal u p M P)

include h in
theorem middle (off : ¬marked B u.ψ (f i)) (iso : Isolated B (f i) u.ε) :
    duration (f i) ≤ 2*spread cal u * Real.log P.N^2 *
      diam (interquartileInterval (clock B u ∘ f) i) := by
  rw [quart_diam h.setup off]
  exact h.lower _ iso

lemma enough (g : ℕ) (bp : 0 < b) (bz : b < u.ζ) (z : u.ζ < 1/100) (d : δ < 1/10) :
    1+δ ≤ ((Sync.size g b-1:ℕ):ℝ)*u.ζ := by
  let m := Sync.size g b
  have zp := bp.trans bz
  have a : 10^4*((g:ℝ)+1)^2 ≤ (m:ℝ)*b := by unfold m Sync.size; exact (div_le_iff₀ bp).mp (Nat.le_ceil _)
  have v : 10000 ≤ (m:ℝ)*u.ζ := by
    nlinarith [mul_le_mul_of_nonneg_left bz.le (Nat.cast_nonneg (α:=ℝ) m),
      Nat.cast_nonneg (α:=ℝ) g]
  have e : (m:ℝ) ≤ ((m-1:ℕ):ℝ)+1 := by
    exact_mod_cast (show m ≤ (m-1)+1 by omega)
  change _ ≤ ((m-1:ℕ):ℝ)*u.ζ
  linarith [mul_le_mul_of_nonneg_right e zp.le]

/-- Data for one pair of cycle parameters. In particular we make no tests at
other pairs in the parameter list. -/
structure Choice (B : VlasovBackground) (u : Settings) (p : LocalTestParams)
    (a b δ : ℝ) (k : ℕ) (f : Sym2 (Fin n) → LocalEdge P) : Prop where
  ap : 0 < a
  bp : b < u.ζ
  zeta : 2*p.lam ≤ u.ζ
  boost : 0 ≤ u.κ ∧ 0 ≤ 10*u.a
  short : 1+δ ≤ ((k-1:ℕ):ℝ)*u.ζ
  delta : -1 < δ
  time : P.N^(-a) < B.T/2
  trees : Stop.Trees (sums B u f P.t₁) k (P.N^(1+δ))
  test : ¬ Sync.Test (· < ·) ⊤ (clock B u ∘ f) (sums B u f P.t₁) k
    (P.N^(-a)) (P.N^b) (P.N^(-(2*a)))

namespace Choice
variable (x : Choice B u p a b δ k f)
include x

lemma positive : 0 < u.ζ := by linarith [p.hlam_pos,x.zeta]

lemma single (G : SimpleGraph (Fin n)) :
    ¬Sync.Single G (clock B u ∘ f) (sums B u f P.t₁) k (P.N^b) (P.N^(-(2*a))) := by
  rintro ⟨S,y,c,m,n,t⟩
  exact x.test ⟨S,loop_mono le_top y,n,t,.inl ⟨c,m⟩⟩

include h in
lemma small (S) (v : loopSet (above G (sums B u f P.t₁) (P.N^u.ζ)) S) :
    S.card ≤ k := by
  obtain ⟨m,w⟩ := loop_above v
  exact (loop_small (show 1 < P.N by linarith [h.setup.n₃]) x.positive x.delta x.short _
    x.trees S (loop_mono le_top m) w).le

include h in
lemma unmarked (he : i ∈ cyclic (above G (sums B u f P.t₁) (P.N^u.ζ))) :
    ¬marked B u.ψ (f i) := by
  obtain ⟨S,y,m⟩ := cyclic_iff.mp he
  have ne : S.Nonempty := ⟨i,m⟩
  have mon : ∀ j, Monotone ((clock B u ∘ f) j) := fun j => mono h.setup B u (f j)
  have hn : 1 ≤ P.N := by linarith [h.setup.n₃]
  have hb := Real.rpow_le_rpow_of_exponent_le hn x.bp.le
  have t := Lag.span hb mon (x.small h (G:=G)) (x.single G)
    (Real.rpow_pos_of_pos P.hN _) le_rfl y ne
  apply Moments.no_flag x.time
  refine (span_controls mon ne m).1.trans (t.trans ?_)
  exact (div_le_self (by positivity) (Real.one_le_rpow hn x.positive.le)).trans
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith [x.ap]))

end Choice

end
end CoulombR12.CycleTimes
