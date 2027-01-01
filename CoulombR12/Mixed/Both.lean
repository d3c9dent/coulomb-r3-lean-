import CoulombR12.Mixed.Centre
import CoulombR12.Mixed.Width

/-! Two isolated copies. The minimum is estimated using only the two
physical centres. Each centre may lie outside the common set. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Mixed
open CoulombR3.Section2.Repeat
variable {N K c s u v p Q τ a b L C I I' : ℝ} {r q : ℝ → ℝ} {J : Set ℝ}

theorem swap (K N : ℝ) (r q : ℝ → ℝ) (J : Set ℝ) (τ : ℝ) :
    onSet K N r q J τ = onSet K N q r J τ := by
  unfold onSet secantKernel
  congr 1
  funext t
  rw [mul_right_comm N,add_comm]

structure Scene (N s c C : ℝ) (r : ℝ → ℝ) where
  reg : Regular s r
  Q : ℝ
  τ : ℝ
  θ : ℝ
  lag : ℝ
  time : τ ∈ Icc 0 s
  gap : 0 < lag
  speed : 0 < Q
  nonneg : 0 ≤ θ
  cap : θ ≤ C
  bound : impulse N s r ≤ C * θ * Q
  near : ∀ t ∈ Icc 0 s, |t-τ| ≤ 4*lag → c * Q * |t-τ| ≤ r t

namespace Scene
variable (F : Scene N s c C r) (G : Scene N u c C q)

def window := {t : ℝ | |t-F.τ| ≤ F.lag}

theorem measurable : MeasurableSet F.window :=
  measurableSet_le (continuous_id'.sub continuous_const).abs.measurable measurable_const

theorem main_one (hn : 0 < N) (hk : 0 ≤ K) (hc : 0 < c) (V : Regular u q)
    (me : MeasurableSet J) (l : J ⊆ Icc 0 s) (m : J ⊆ Icc 0 u) (w : J ⊆ F.window) :
    onSet K N r q J F.τ ≤ K/c * (Real.sqrt (impulse N s r * impulse N u q) +
      impulse N u q) / F.Q :=
  Mixed.one hn hk F.reg V me l m hc F.speed (fun t ht => F.near t (l ht) ((show |t-F.τ| ≤ F.lag from w ht).trans (by linarith [F.gap])))

theorem main_both (hn : 0 < N) (hk : 0 ≤ K) (hc : 0 < c) (hC : 1 ≤ C)
    (me : MeasurableSet J) (l : J ⊆ Icc 0 s) (m : J ⊆ Icc 0 u)
    (w : J ⊆ F.window) (w' : J ⊆ G.window) :
    min (onSet K N r q J F.τ) (onSet K N r q J G.τ) ≤
      2*(K/c)*C^(2:ℝ)*(min F.θ G.θ)^(1/4:ℝ) := by
  rw [swap K N r q J G.τ]
  exact lemma_2_3_mixedpulse_both_isolated (div_nonneg hk hc.le) hC F.speed G.speed
    (impulse_nn hn F.reg) (impulse_nn hn G.reg) F.nonneg G.nonneg F.bound G.bound F.cap
    G.cap (F.main_one hn hk hc G.reg me l m w) (G.main_one hn hk hc F.reg me m l w')

theorem both (hn : 0 < N) (hk : 0 ≤ K) (hc : 0 < c) (hC : 1 ≤ C)
    (me : MeasurableSet J) (l : J ⊆ Icc 0 s) (m : J ⊆ Icc 0 u)
    (w : J ⊆ F.window) (w' : J ⊆ G.window) :
    (⨅ z, onSet K N r q J z) ≤ 2*(K/c)*C^(2:ℝ)*(min F.θ G.θ)^(1/4:ℝ) := by
  have b := centred hn hk F.reg G.reg me l m
  exact (le_min (b F.τ) (b G.τ)).trans (F.main_both G hn hk hc hC me l m w w')

end Scene

variable {k : ℕ} {P : GroupSystem k} {i j : Fin k}

def scene (F : Profile P i j) (cap : pulseTheta P.N F.p F.Q ≤ C) (bound : F.K₂ ≤ C) :
    Scene P.N P.t₁ F.c C (P.r i j) where
  reg := ⟨F.r_cont,F.hsep⟩
  Q := F.Q
  τ := F.tau
  θ := pulseTheta P.N F.p F.Q
  lag := F.lag
  time := F.htau
  gap := F.law.lp
  speed := F.hQ
  nonneg := by unfold pulseTheta; positivity [P.hN,F.p_pos,F.hQ]
  cap := cap
  bound := by
    have h : impulse P.N P.t₁ (P.r i j) ≤ F.K₂ * pulseTheta P.N F.p F.Q * F.Q :=
      F.law.total.2
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right bound (by unfold pulseTheta; positivity [P.hN,F.p_pos,F.hQ]))
      F.hQ.le)
  near := by
    intro t ht l
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left F.p_pos.le) F.hc.le).trans
      (F.wide _ F.htau t ht l (F.minimum t ht))
end Passages.Mixed
end
end CoulombR12
