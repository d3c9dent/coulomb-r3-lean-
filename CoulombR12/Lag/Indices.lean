import CoulombR12.Lag.Clip

/-! A uniform loop length bound at the first exterior scale of the revised list. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Lag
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
open Reduction.Blocks Exterior
open Passages.Individual
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n} {L ζ : ℝ}
attribute [local irreducible] Sync.size
open Moments (Lane spread clock)
variable {G : SimpleGraph (Fin n)}

abbrev lo (w : Coordinates.Range) := Scales.lo w 0 0
abbrev hi (w : Coordinates.Range) := Scales.hi w 0 0
abbrev length (w : Coordinates.Range) := Sync.size w.g (hi w)

lemma apart (w : Coordinates.Range) : 0 < lo w ∧ lo w < hi w ∧ hi w < w.ζ := by
  obtain ⟨a,b,_⟩ := Scales.bounds w 0 0
  have p := a.trans b
  have q := Scales.reserve w
  change 100*((w.g:ℝ)+1)*hi w < w.p.nu at q
  refine ⟨a,b,?_⟩
  change 0 < hi w at p
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) w.g) p.le,w.p.hnu_lt,w.hz,w.p.hlam_pos]

lemma large (w : Coordinates.Range) : 1+w.δ' ≤ ((length w-1:ℕ):ℝ)*w.ζ := by
  obtain ⟨a,h,z⟩ := apart w
  have zp := a.trans (h.trans z)
  have u : 10^4*((w.g:ℝ)+1)^2 ≤ (length w:ℝ)*hi w :=
    by unfold length Sync.size; exact (div_le_iff₀ (a.trans h)).mp (Nat.le_ceil _)
  have v : 10000 ≤ (length w:ℝ)*w.ζ := by
    have gg : 0 ≤ (w.g:ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left z.le (Nat.cast_nonneg (α:=ℝ) (length w))]
  have i : (length w:ℝ) ≤ ((length w-1:ℕ):ℝ)+1 := by
    exact_mod_cast (show length w ≤ (length w-1)+1 by omega)
  linarith [mul_le_mul_of_nonneg_right i zp.le,w.hu,w.hu']

structure Bounds (D : Calibration B) (w : Coordinates.Range) (A : Settings) (M N : ℝ) : Prop where
  z : A.ζ = w.ζ
  toll : 0 ≤ A.κ ∧ 0 ≤ 10*A.a
  m : 1 ≤ M
  time : N^(-lo w) < B.T/2
  one : 2*spread D A*Real.log N^2 * N^(-(2*lo w)) ≤ 1/4
  two : (2*M*(2*spread D A*Real.log N^2)+1)*N^(-(2*lo w)) < 1/2

theorem bounds (D : Calibration B) (z : A.ζ = w.ζ) (a : 0 ≤ A.κ) (b : 0 ≤ A.a)
    (m : 1 ≤ M) : ∀ᶠ n : ℕ in atTop, Bounds D w A M n := by
  have p := (apart w).1
  apply (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
  filter_upwards [Sync.budget p (by positivity [Moments.spread_pos D A] : 0 < 2*spread D A) m,
    (tendsto_rpow_neg_atTop p).eventually (gt_mem_nhds (half_pos B.hT))] with N h t
  rw [show -2*lo w = -(2*lo w) by ring] at h
  exact ⟨z,⟨a,by positivity⟩,m,t,h.1,h.2⟩

structure Source (D : Calibration B) (w : Coordinates.Range) (A : Settings)
    (Λ : Finset ℝ) (d M : ℝ) (f : Sym2 (Fin n) → LocalEdge P) : Prop where
  lane : Lane D A w Λ d M 0 P
  bounds : Bounds D w A M P.N
  safe : Pruning.Safe B w A f
  trees : Stop.Trees (sums B A f P.t₁) (length w) (P.N^(1+w.δ'))


end
end CoulombR12.Lag
