import CoulombR12.TwoIntegral.Level

/-! Uniform speed and kernel costs for every prefix used in the simultaneous time integration. -/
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

variable {h : History F w A n μ} {b : Scales V E}
    {L₁ : Scene (Monitor.clock F) V}

lemma cap (r : Level n μ E C K W) (b : Scales V E) (gain : Bool)
    (cnt : P.N = (n:ℝ)) (v : Tight a P μ X Y D) (le : D ≤ Z) (st : t ≤ P.t₁) :
    (r.model b gain).cap (Monitor.clock F) X Y t (ENNReal.ofReal (Z/thin μ n)) := by
  intro i e f
  have u : thick μ n ≤ (r.model b gain).width i e f := (r.model b gain).width_ge i e f
  have p := v t st ((r.model b gain).width i e f)
  rw [cnt] at p
  have sub : untilTime (Monitor.clock F) t ⊆ Icc (-a) t := fun _ m => ⟨m.1.1,m.2⟩
  exact (peak_mono sub).trans ((p u).trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right le (ShortTwo.cutoffs r.n₁ r.mp).pos.le)))

lemma past_test (r : Level n μ E C K W) (hx : Moves (Monitor.clock F) X)
    (hy : Moves (Monitor.clock F) Y) (v : Speed a P X Y (C*Q))
    (q : 0 ≤ Q) (ok : t ∈ Kick.span (Monitor.clock F)) (st : t ≤ P.t₁) :
    past (Monitor.clock F) K Q X Y t :=
  hx.past_of hy ok fun _ m => (v _ ⟨m.1.1,m.2.trans st⟩).trans
    (mul_le_mul_of_nonneg_right r.ck q)

def First (h : History F w A n μ) (gain : Bool) :=
  gain = true → ∀ g, h.o = some g → PairKernel.FirstRange F.base A g

def Avoid (h : History F w A n μ) (u : V → Fin n) (S : Finset V) :=
  ∀ x ∈ S, ∀ g, h.o = some g → u x ≠ g.left ∧ u x ≠ g.right

namespace Supported
variable (v : Supported h b B u L τ) (c : Uniform F w A E C n)
    (r : Level n μ E C K W) (fr : First h gain)
include v c r fr

lemma direct (mv : ∀ i, Moves (Monitor.clock F) (L i)) (a : B.Adj x y)
    (dt : t ∈ Kick.span (Monitor.clock F)) (st : t ≤ h.P.t₁) :
    past (Monitor.clock F) K ((r.model b gain).rate s(x,y)) (L x) (L y) t ∧
    (r.model b gain).cap (Monitor.clock F) (L x) (L y) t ((r.model b gain).direct s(x,y)) := by
  let q := b.q s(x,y)
  change past _ K (if gain then q else 1) _ _ _ ∧
    (r.model b gain).cap _ _ _ _ (ENNReal.ofReal
      (C*expansion n gain / ((if gain then q else 1) * thin μ n)))
  by_cases d : gain = true
  · obtain ⟨e,i,o,m⟩ := v.mark x y a
    obtain ⟨_,s,z⟩ := (c h).direct (v.inside x) (v.inside y) i
      ⟨o,fun g j _ => fr d g j⟩ m (v.paths x) (v.paths y)
    rw [expansion,ite_eq_left d,ite_eq_left d,mul_one,
      show C/(q*thin μ n) = C/q/thin μ n by ring]
    exact ⟨past_test r (mv x) (mv y) s (b.qp _).le dt st,
      cap r b gain h.count z le_rfl st⟩
  obtain ⟨s,z⟩ := (c h).all (v.inside x) (v.inside y) (v.inj.ne a.ne) (v.paths x) (v.paths y)
  rw [expansion,ite_eq_right d,ite_eq_right d,one_mul]
  rw [h.count] at z
  exact ⟨past_test r (mv x) (mv y) (by simpa only [mul_one] using s) zero_le_one dt st,
    cap r b gain h.count z le_rfl st⟩
end Supported

end
end CoulombR12.TwoIntegral
