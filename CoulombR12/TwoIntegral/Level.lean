import CoulombR12.TwoIntegral.History

/-! Common constants and normalized product on the retained edges. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoIntegral
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open TreeVolume
open Passages Passages.Angles
open CoulombR3.Section3.TwoChords hiding Model Scene
open TwoChords.CoreGraph SimpleGraph Section2.Sync
open TwoChords.Residence (base thin thick Moves)
open CoulombR3.Section4.Marginal (Free)
open VelocityTest Reduction
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open CoulombR12.ShortRank (Model Scene)
open CoulombR12.PairKernel (Admit Conclusion Regime Dyadic Speed Tight)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
variable {n k : ℕ} {a σ E C K H D Z M μ Q R d t W N : ℝ}
    {P : GroupSystem n} {A : Graph.Settings} {F : FlowData a σ} {w : Coordinates.Range}
    {X Y : ℝ → PhasePoint} {O : Set (Fin n)} {o : Option (LocalEdge P)}
    {V : Type} [Fintype V] [DecidableEq V] {G B : SimpleGraph V}
    {S : Finset V} {i j x y z : V} {u : V → Fin n}
    {L : V → ℝ → PhasePoint} {τ : Sym2 V → ℝ} {e f : Sym2 V}
    {J : V → PhasePoint} {gain : Bool}

structure Level (n : ℕ) (μ E C K W : ℝ) : Prop where
  n₁ : 1 ≤ (n:ℝ)
  mp : 0 ≤ μ
  one : 1 ≤ C
  large : 4 ≤ K
  ck : C ≤ K
  ek : E ≤ K
  fixed : 1 ≤ W

def expansion (n : ℕ) (gain : Bool) : ℝ := if gain then 1 else (n:ℝ)^(1/3:ℝ)

lemma expansion_one (pn : 1 ≤ (n:ℝ)) (gain : Bool) : 1 ≤ expansion n gain := by
  unfold expansion
  split
  · exact le_rfl
  exact Real.one_le_rpow pn (by norm_num)

namespace Level
variable (r : Level n μ E C K W) (b : Scales V E)

def model (gain : Bool) : Model V where
  C := K
  b := thin μ n
  base := base μ n
  R := thick μ n
  fixed := W
  loss := C*expansion n gain
  gain := gain
  p := b.p
  q := b.q
  tag := b.tag
  measurable := b.meas
  cp := zero_lt_one.trans_le (r.one.trans r.ck)
  cut := ShortTwo.cutoffs r.n₁ r.mp
  rp := Real.rpow_pos_of_pos (zero_lt_one.trans_le r.n₁) _
  up := r.fixed
  dp := one_le_mul_of_one_le_of_one_le r.one (expansion_one r.n₁ _)
  pp := b.pp
  qp := b.qp
  qt := b.qt

lemma fit (e : Sym2 V) : (r.model b gain).p e ≤ K*(r.model b gain).q e :=
  (b.fit e).trans (mul_le_mul_of_nonneg_right r.ek (b.qp _).le)

end Level

namespace Scales
variable (b : Scales V E)

def test (L : V → ℝ → PhasePoint) : Sym2 V → ℝ → ℝ≥0∞ :=
  Sym2.lift ⟨fun x y => WIntegrand E (b.p s(x,y)) (b.q s(x,y))
      (fun t => (L x t).1) (fun t => (L x t).2)
      (fun t => (L y t).1) (fun t => (L y t).2),
    fun x y => by
      funext t
      dsimp only
      rw [Sym2.eq_swap (a := x) (b := y)]
      exact WIntegrand_comm ..⟩

def product (B : SimpleGraph V) (L : V → ℝ → PhasePoint) (τ : Sym2 V → ℝ) :=
  ∏ e ∈ B.edgeFinset, b.test L e (τ e)

lemma below (r : Level n μ E C K W) (L : V → ℝ → PhasePoint)
    (gain : Bool) (e : Sym2 V) (t : ℝ) :
    b.test L e t ≤ (r.model b gain).test L e t := by
  obtain ⟨⟨x,y⟩,rfl⟩ := e.exists_rep
  change WIntegrand E (b.p s(x,y)) (b.q s(x,y)) (fun t => (L x t).1)
    (fun t => (L x t).2) (fun t => (L y t).1) (fun t => (L y t).2) t ≤
    WIntegrand K (b.p s(x,y)) (b.q s(x,y)) (fun t => (L x t).1)
    (fun t => (L x t).2) (fun t => (L y t).1) (fun t => (L y t).2) t
  unfold WIntegrand
  split
  next h =>
    rw [ite_eq_left ⟨h.1.trans (mul_le_mul_of_nonneg_right r.ek (b.pp _).le),
      h.2.trans (mul_le_mul_of_nonneg_right r.ek (b.qp _).le)⟩]
  exact bot_le

end Scales

end
end CoulombR12.TwoIntegral
