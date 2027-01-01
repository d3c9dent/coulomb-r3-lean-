import CoulombR12.Monitor.Restrict

/-! A positive stopped physical history and the precise graph and
local hypotheses that hold on it. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit CoulombR3.Section2.PrefixMass
namespace CoulombR12.Monitor
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
open Passages
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C T Tbar A ψ c β γ r v s t Q a b L D : ℝ} {p : LocalTestParams} {P : GroupSystem n}
  {e f : LocalEdge P} {u : Graph.Settings} {r₁ : Coordinates.Range}

open Initial (background)
open Marks Sync
open CoulombR3.Section4.Marginal (Free)
variable {F : FlowData a T} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {Z : ℝ} {Λ : Finset ℝ} {l : Sym2 (Fin n) → LocalEdge P}

variable {w : Targets}


structure Stopped (F : FlowData a T) (r : Coordinates.Range) (u : Graph.Settings)
    (D Z : ℝ) (Λ : Finset ℝ) (w : Targets) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (x : Free n) : Prop where
  orbit : Strong.IsOrbit F.extended x.val P.t₁ P
  pos : 0 < P.t₁
  first : Stop.First (fires F r u D Z Λ w hn hc x) T P.t₁

lemma to_stop (o : Strong.IsOrbit F.extended x.val T P) (H : Setup P)
    (m : s ∈ Icc 0 P.t₁) (p : 0 < s)
    (h : Stop.First (fires F r₁ u D Z Λ w hn hc x) T s) :
    Stopped (P:=H.slice m) F r₁ u D Z Λ w hn hc x := by
  refine ⟨H.orbit m o,p,h.mem,fun t ht v => h.before t ht ((H.previous m ht.2.le).mp v),?_⟩
  exact h.hit.imp_right (H.previous m le_rfl).mpr

namespace Stopped
variable (h : Stopped F r₁ u D Z Λ w hn hc x)
include h

lemma setup : Setup P := by
  have k := h.orbit.physical.size
  exact ⟨⟨h.orbit.physical.zero,by rw [k]; exact_mod_cast hn⟩,k⟩

lemma earlier : ∀ t ∈ Ico 0 P.t₁, ¬ Graph.cross r₁ (background F) u D Z hn (labels hn hc) t :=
  fun t ht g => h.first.before t ht (Or.inl g)

lemma none : ∀ t ∈ Ico 0 P.t₁, ¬ localHit r₁ T u.Tbar u.A P t :=
  fun t ht g => h.first.before t ht (.inr (.inl g))

lemma safe_at (i : ℕ) (hi : i ≤ r₁.g+1) (ht : t ∈ Ico 0 P.t₁) :
    PrefixMass.Safe P (Scales.params r₁ i) T u.Tbar u.A t :=
  safe h.setup fun v => h.none t ht ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),v⟩

lemma local_end (i : ℕ) (hi : i ≤ r₁.g+1) :
    NoStrictPhysicalLocalTests P (Scales.params r₁ i) T u.Tbar u.A :=
  first_tests h.setup.h0 (F.ha.trans_le F.haT) h.setup.n₃ h.pos (fun _ => h.safe_at i hi)

lemma past : Graph.Past (background F) r₁ u D Z Λ P := by
  refine ⟨⟨h.setup.h0,h.pos,h.setup.n₃,u.tp,u.ap,?_⟩,⟨hn,hc,h.earlier⟩,?_⟩
  · exact fun t ht e g => h.first.before t ht (.inr (.inr (.inr (.inl ⟨e,g⟩))))
  intro v hv
  have q := h.safe_at 0 (by omega) hv
  rw [Scales.initial r₁] at q
  exact q

lemma endpoint (delta : r₁.δ' ≤ r₁.p.deltaStar) (term : Graph.Terminal r₁ D Z n) :
    Graph.controlled r₁ (background F) u D Z hn (labels hn hc) P.t₁ ∧
    Graph.Consequences r₁ (background F) u D Z hn (labels hn hc) P.t₁ ∧
    Graph.Physical r₁ (background F) u P :=
  Graph.at_first h.orbit delta term h.past.tests h.earlier

lemma at_rank (delta : r₁.δ' ≤ r₁.p.deltaStar) (term : Graph.Terminal r₁ D Z n)
    (g : Graph.cross r₁ (background F) u D Z hn (labels hn hc) P.t₁) :
    ∃ j ∈ Finset.range (5*r₁.K),
      Graph.rank (background F) u D Z hn (labels hn hc) j P.t₁ = FirstEquality.boundAt r₁ n j := by
  obtain ⟨j,m,a⟩ := g
  obtain ⟨q,c,_⟩ := h.endpoint delta term
  refine ⟨j,Finset.mem_range.mpr (lt_of_not_ge ?_),le_antisymm (q j m) a⟩
  exact fun e => (c.top j e m).not_ge a

end Stopped
end
end CoulombR12.Monitor
