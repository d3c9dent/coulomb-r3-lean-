import CoulombR12.Pruning.Table

/-! Every strict cycle test is false at the stopping time. The tree bound here uses the actual finite maximum of the new lists. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Pruning
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph Angles Individual Dates Extraction Sync Moments
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.FirstEquality (boundAt Gaps)
open CoulombR3.Section2.Reduction.Blocks (embedEdge)
open CoulombR3.Section3.PinMoment (edge)
open CoulombR3.Section4.Marginal (Free)
variable {n g k i j m l b₀ : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {j₀ : Sym2 (Fin n)} {J : Pins.Request n} {τ : Pins.Times n}
    {F : FlowData a T} {x₀ : Free n} {w₀ : Monitor.Targets}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Sync.size Scales.levels
open Monitor
open Section2.Background

def Safe (B : VlasovBackground) (r : Coordinates.Range) (u : Settings)
    (f : Sym2 (Fin n) → LocalEdge P) :=
  ∀ l ≤ r.g, ∀ j < r.J, ¬Sync.Test (· < ·) ⊤ (Moments.clock B u ∘ f)
    (sums B u f P.t₁) (Sync.size r.g (Scales.hi r l j))
    (P.N^(-Scales.lo r l j)) (P.N^(Scales.hi r l j)) (P.N^(-(2*Scales.lo r l j)))

theorem safe (h : Stopped F r u D Z Λ w₀ hn hc x₀) :
    Safe F.base r u (labels hn hc) := by
  have z : Graph.Setup P := ⟨h.setup.h0,h.setup.n₃⟩
  have v : ¬loops (· < ·) F r u (labels hn hc) P.t₁ :=
    last_loop z h.orbit h.pos (fun t m q => h.first.before t m (.inr (.inr (.inl q))))
  intro l hl j hj q
  rw [h.setup.size] at q
  exact v ⟨l,Finset.mem_range.mpr (Nat.lt_succ_of_le hl),j,Finset.mem_range.mpr hj,q⟩

def SmallTrees (r : Coordinates.Range) (D Z : ℝ) (k n : ℕ) :=
  ∀ {B : VlasovBackground} {u : Settings} {P : GroupSystem n}
    {hn : 3 ≤ n} {f : Sym2 (Fin n) → LocalEdge P}, Graph.Setup P → 0 < P.t₁ →
    controlled r B u D Z hn f P.t₁ → Stop.Trees (sums B u f P.t₁) k ((n:ℝ)^(1+r.δ'))

theorem small_trees (r : Coordinates.Range) (k : ℕ) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, SmallTrees r D Z k n := by
  filter_upwards [small_tree29 r.hk r.hd (r.hd'.trans r.hu) r.hd' k] with Z h D dp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h D dp)] with n t
  intro B u P hn f q p c
  have m : P.t₁ ∈ Icc 0 P.t₁ := right_mem_Icc.mpr p.le
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact t (G:=⊤) (flags B u.ψ f) (Real.rpow_pos_of_pos np u.ζ) _
    (fun j => (q.total_pos B u (f j) m).le) (Graph.stamps B u hn f P.t₁) (fun _ _ => measureReal_nonneg)
    (fun j => q.sum_stamps B u (f j) m _) c

theorem trees (h : Stopped F r u D Z Λ w₀ hn hc x₀)
    (delta : r.δ' ≤ r.p.deltaStar) (term : Graph.Terminal r D Z n)
    (t : SmallTrees r D Z k n) :
    Stop.Trees (sums F.base u (labels hn hc) P.t₁) k (P.N^(1+r.δ')) := by
  rw [h.setup.size]
  exact t ⟨h.setup.h0,h.setup.n₃⟩ h.pos (h.endpoint delta term).1


end
end CoulombR12.Pruning
