import CoulombR12.CycleTime.Lags
import CoulombR3.Section3.LagWindow

/-! A single squared transition on a common domain including one other constrained time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTime
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong
open CoulombR3.Section2.Background
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}
open Returns.Chart (Twin Dates gap record record_of_hit record_meas record_finite)
variable {D B η κ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ} {z : Twin}
variable {l h b w f v : V} {m J A L D₁ δ : ℝ}

variable {Z : V → Motion} {p q J : V → ℝ} {G E : Set (V → ℝ)}

structure Ready (c : Circuit V) (K : Set PhasePoint) (Z : V → Motion)
    (p q J : V → ℝ) (D C : ℝ) (G : Set (V → ℝ)) : Prop where
  cp : 2 ≤ C
  dp : 0 < D
  jp : ∀ b, 0 < J b
  pp : ∀ b, 0 < p b
  qp : ∀ b, 0 < q b
  mkSet : MeasurableSet K
  orbit : ∀ b, Measurable (uncurry (Z b))
  meas : MeasurableSet G
  mp : ∀ t ∈ G, ∀ i b, MeasurePreserving (Z b (t i)) volume volume
  small : ∀ t ∈ G, ∀ i j, |t i-t j| ≤ 2
  span : ∀ t ∈ G, ∀ i j, |t i-t j| ≤ C*D
  cost : ∀ i, ∃ X, (∀ t ∈ G, (t i,t (c.after i)) ∈ X) ∧
    Tariff K (Z i) (p i) (q i) (p (c.after i)) (q (c.after i)) C (J i) X

lemma Ready.sub (a : Ready c K Z p q J D C G) (m : MeasurableSet E) (e : E ⊆ G) :
    Ready c K Z p q J D C E := by
  refine { a with
    meas := m
    mp := fun t h => a.mp t (e h)
    small := fun t h => a.small t (e h)
    span := fun t h => a.span t (e h)
    cost := ?_ }
  intro i
  obtain ⟨X,m,r⟩ := a.cost i
  exact ⟨X,fun t h => m _ (e h),r⟩

def base (n : ℕ) (D C : ℝ) := 2*(2*(C*D))^(n-3)/D

lemma base_pos (n : ℕ) (dp : 0 < D) (cp : 0 < C) : 0 < base n D C := by
  unfold base; positivity

def speed (c : Circuit V) (q : V → ℝ) (i : V) := q i * q (c.after i)
def size (c : Circuit V) (q J : V → ℝ) (D C : ℝ) (i : V) :=
  base (Fintype.card V) D C * J i / (speed c q i)^3

lemma Ready.pos (a : Ready c K Z p q J D C G) (i : V) : 0 < size c q J D C i :=
  div_pos (mul_pos (base_pos _ a.dp (by linarith [a.cp])) (a.jp i))
    (pow_pos (mul_pos (a.qp i) (a.qp _)) _)

lemma Ready.estimate (a : Ready c K Z p q J D C G) (i : V)
    (e : v ≠ i) (e' : v ≠ c.after i) (n : w ≠ v)
    (rp : 0 < r) (lp : 0 < L) (lower : ∀ t ∈ G, r*D ≤ Lag.gap c t i)
    (upper : ∀ t ∈ G, Lag.gap c t i ≤ C*(r*D))
    (extra : ∀ t ∈ G, |t v - t w| ≤ L*D) :
    CycleBox.slice c K Z p q i (volume.restrict G) ≤
      ENNReal.ofReal (size c q J D C i * L / r^2) := by
  rcases G.eq_empty_or_nonempty with rfl|⟨t,h⟩
  · simp [CycleBox.slice]
  have dp := a.dp
  have cp : 0 < C := by linarith [a.cp]
  obtain ⟨X,s,b⟩ := a.cost i
  obtain ⟨E,m,f,k⟩ := b (r*D) (mul_pos rp dp) ((lower t h).trans (a.small t h _ _))
  refine (project (c.after_ne i) e e' n a.meas m (energy_m a.mkSet (a.orbit i))
    (fun t h => f _ (s t h) (lower t h) (upper t h)) (fun t h b => a.span t h b i) extra).trans
    ((mul_le_mul' k le_rfl).trans_eq ?_)
  have j := a.jp i
  have u := a.qp i
  have y := a.qp (c.after i)
  unfold level size speed base
  rw [←ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply congrArg _
  field_simp


end
end CoulombR12.CycleTime
