import CoulombR12.TwoIntegral.FreeCost

/-! Summed octave cost at the lower span in eq:laglow, H = 3G. -/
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

variable {b : Scales V E} {s : ℝ} {J₀ : Anchor.Pair} {f : Integrand V} {l : G.Walk x x}

def lowPrice (F : FlowData a σ) (C K R H : ℝ) (k : ℕ) : ℝ≥0∞ :=
  16 * ShortRank.Model.lowConst (Monitor.clock F) F.field K R k * ENNReal.ofReal (C*H)

lemma lowPrice_fin (F : FlowData a σ) (C K R H : ℝ) (k : ℕ) :
    lowPrice F C K R H k ≠ ⊤ := by
  unfold lowPrice
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ShortRank.Model.lowConst_fin _ _ _ _ _))
    ENNReal.ofReal_ne_top

def delay (n : ℕ) (H ν : ℝ) := H⁻¹*(n:ℝ)^(-μ₀-2*ν)

lemma delay_pos {ν : ℝ} (pn : 1 ≤ (n:ℝ)) (hp : 0 < H) : 0 < delay n H ν :=
  mul_pos (inv_pos.mpr hp) (Real.rpow_pos_of_pos (zero_lt_one.trans_le pn) _)

lemma low_factor {ν : ℝ} (cp : 1 ≤ C) (pn : 1 ≤ (n:ℝ)) (hp : 0 < H) :
    ENNReal.ofReal (C*(n:ℝ)^(1/3:ℝ)/thin μ₀ n) *
        ENNReal.ofReal (delay n H ν)⁻¹ =
      ENNReal.ofReal (C*H) *
        ENNReal.ofReal ((thin μ₀ n)⁻¹ * (n:ℝ)^(1/3+μ₀+2*ν)) := by
  have nc := zero_lt_one.trans_le cp
  have np := zero_lt_one.trans_le pn
  have b : 0 < thin μ₀ n := Real.rpow_pos_of_pos np _
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [delay,show -μ₀-2*ν = -(μ₀+2*ν) by ring,Real.rpow_neg np.le,
    show (1/3+μ₀+2*ν) = (1/3:ℝ)+(μ₀+2*ν) by ring,Real.rpow_add np (1/3:ℝ) (μ₀+2*ν)]
  simp only [mul_inv_rev,inv_inv]
  ring

lemma low_bound {ν : ℝ} (c : Uniform F w A E C n)
    (r : Level n μ₀ E C K (C*(n:ℝ)^(1/3:ℝ))) (hp : 0 < H)
    (g : Twice G) (cy : l.IsCycle) (z : Cover F G b)
    (count : Fintype.card V ≤ k) (rn : 0 ≤ R)
    (h : Low F w A n G l R (delay n H ν) b f) :
    lowIntegral G f ≤ lowPrice F C K R H k *
      ENNReal.ofReal ((thin μ₀ n)⁻¹ * (n:ℝ)^(1/3+μ₀+2*ν)) := by
  have y := free_cost c r le_rfl g cy z count rn (delay_pos r.n₁ hp) h
  unfold lowPrice
  rw [mul_assoc (16 * _),←low_factor r.one r.n₁ hp,←mul_assoc]
  exact y

end
end CoulombR12.TwoIntegral
