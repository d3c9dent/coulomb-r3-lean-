import CoulombR12.TwoCover.Select

/-! Measurable restrictions for summing over finitely many fixed windows. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoCover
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
open CoulombR12.TwoIntegral hiding Scales
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
variable {n k : ℕ} {a σ E C K H D Z M μ Q R d t W N : ℝ}
    {P : GroupSystem n} {A : Graph.Settings} {F : FlowData a σ} {w : Coordinates.Range}
    {X Y : ℝ → PhasePoint} {O : Set (Fin n)} {o : Option (LocalEdge P)}
    {V : Type} [Fintype V] [DecidableEq V] {G B : SimpleGraph V}
    {S : Finset V} {i j x y z : V} {u : V → Fin n}
    {L : V → ℝ → PhasePoint} {τ : Sym2 V → ℝ} {e f : Sym2 V}
    {J : V → PhasePoint} {gain : Bool}
variable {P₁ P₂ : Finset (Sym2 V)} {b : TwoIntegral.Scales V E} {s : ℝ}
    {f : Integrand V} {J₀ : Anchor.Pair} {l : G.Walk x x}

namespace Family
variable (p : Family F)

def multiplicity (k : ℕ) := (p.centres.card + 1)^(k*k)

lemma count (u : Fintype.card V ≤ k) :
    Fintype.card (Sym2 V → p.centres) ≤ p.multiplicity k := by
  have v : Surjective (fun j : V × V => s(j.1,j.2)) := fun e => e.exists_rep
  have a := Fintype.card_le_of_surjective _ v
  rw [Fintype.card_prod] at a
  rw [Fintype.card_fun,Fintype.card_coe,multiplicity]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (a.trans (Nat.mul_le_mul u u)))

def hit (B : SimpleGraph V) (c : Sym2 V → p.centres) : Set (Sym2 V → ℝ) :=
  {τ | ∀ e ∈ B.edgeFinset, τ e ∈ p.tag c e}

lemma hit_m (B : SimpleGraph V) (c : Sym2 V → p.centres) :
    MeasurableSet (p.hit B c) := by
  simp only [hit,ofPred_forall]
  exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
    (measurable_pi_apply e) isOpen_ball.measurableSet

def part (b : TwoIntegral.Scales V E) (G B : SimpleGraph V)
    (f : Integrand V) (c : Sym2 V → p.centres) : Integrand V :=
  fun J => if Cover F G (p.refineScales b c) then (p.hit B c).indicator (f J) else 0

lemma part_m (b : TwoIntegral.Scales V E) (G B : SimpleGraph V)
    (mf : Measurable (uncurry f)) (c : Sym2 V → p.centres) :
    Measurable (uncurry (p.part b G B f c)) := by
  unfold part
  by_cases h : Cover F G (p.refineScales b c)
  · simp only [ite_eq_left h]
    exact Measurable.ite (measurable_snd (p.hit_m B c)) mf measurable_const
  simp only [ite_eq_right h]
  exact measurable_const

lemma pos {p : Family F} {c : Sym2 V → p.centres}
    (hp : p.part b G B f c J τ ≠ 0) :
    Cover F G (p.refineScales b c) ∧ τ ∈ p.hit B c ∧
      f J τ ≠ 0 ∧ p.part b G B f c J τ = f J τ := by
  by_cases q : Cover F G (p.refineScales b c)
  · have m : τ ∈ p.hit B c := by
      by_contra h
      exact hp (by simp only [part,ite_eq_left q,indicator_of_notMem h])
    have e : p.part b G B f c J τ = f J τ := by simp only [part,ite_eq_left q,indicator_of_mem m]
    exact ⟨q,m,fun t => hp (e.trans t),e⟩
  exact (hp (by simp [part,q])).elim

lemma dominates (b : TwoIntegral.Scales V E) (w : B ≤ G)
    (v : ∀ J τ, f J τ ≠ 0 → Small F G B τ) (J : V → PhasePoint) (τ : Sym2 V → ℝ) :
    f J τ ≤ ∑ c, p.part b G B f c J τ := by
  by_cases t : f J τ = 0
  · rw [t];exact bot_le
  obtain ⟨c,a,m⟩ := p.select b w (v J τ t)
  refine le_trans ?_ (Finset.single_le_sum (f:=fun c => p.part b G B f c J τ)
    (fun _ _ => bot_le) (Finset.mem_univ c))
  rw [part,ite_eq_left a,indicator_of_mem (show τ ∈ p.hit B c from m)]
end Family

end
end CoulombR12.TwoCover
