import CoulombR12.Plain.Ticket

/-! On a cyclic unmarked edge the cap forces enough physical mass even after enlargement. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Plain
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y s : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open TreeVolume (Ed Times label Orientation Away bridges lost taxCount discounted)
open FirstEquality (Ticket Tickets rank retained omitted mem_label chords)
open Successive (Proper)
open Coordinates.Range (Mode)
attribute [local instance high] Replay.liveEq
variable {G₀ M₀ g : ℕ} {q₁ : Branch H} {t₀ : H.verts → ℝ} {ξ : H.verts}
    {J₂ J₃ : SimpleGraph H.verts} {α : Orientation q₀}
    {a₀ : Ticket w g H}


open Reduction
open Passages.Graph (boost boosted gain raised realMass toll)
variable {B₁ : CoulombR12.Route.Frame H.verts a σ}
    {Q₁ : Finset (Sym2 H.verts)} {t₁ : Times q₀}
    {ask : GroupSystem n → Times q₀ → Prop}

def Dense (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (H : Full n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  ∀ e ∈ cyclic H.coe, (n:ℝ)^(-4/(w.K:ℝ)) ≤
    Graph.total B A (edge H hn hc e) P.t₁

lemma dense (p : H ∈ Pins.underlying (Extraction.pool w B A ε D Z P.t₁ hn
    (labels hn hc) ⊥ (Extraction.simple w n))) : Dense w B A H hn hc := by
  obtain ⟨X,⟨_,_,_,_,h,_⟩,rfl⟩ := (Pins.underlying_iff _ _).mp p
  intro e m
  exact transfer_present X (⊥ : X.1.sub.coe.Subgraph)
    (w:=Graph.sums B A (labels hn hc) P.t₁)
    (t:=(n:ℝ)^(-4/(w.K:ℝ))) (fun j q => h j ⟨q.1,by simp,q.2.2⟩) e m (by simp)

structure Room (w : Coordinates.Range) (A : Graph.Settings) : Prop where
  cap : 4/(w.K:ℝ) < A.κ
  gain : 4/(w.K:ℝ)+A.κ ≤ Monitor.α₀

lemma physical {e : LocalEdge P} (s : Graph.Setup P) (l : Room w A)
    (off : ¬Marks.marked B A.ψ e)
    (h : P.N^(-4/(w.K:ℝ)) ≤ Graph.total B A e P.t₁) :
    P.N^(-Monitor.α₀) ≤ Marks.weight e B.T A.Tbar A.A := by
  have n₁ : 1 < P.N := by linarith [s.n₃]
  rw [Graph.total,ite_eq_right off] at h
  rw [←s.real_end B A e]
  by_cases a : realMass B A e P.t₁ < raised B A e P.t₁
  · obtain ⟨c,b⟩ := boosted a
    have q : P.N^(-A.κ) < e.initialScale := by
      by_contra! t
      have a₀ := h.trans c
      rw [Graph.toll,ite_eq_left t] at a₀
      exact (Real.rpow_lt_rpow_of_exponent_lt n₁ (show -A.κ < -4/(w.K:ℝ) by
        rw [neg_div]; linarith [l.cap])).not_ge a₀
    have u := (s.gain_bounds B A e P.t₁).2.trans (min_le_right ..)
    have v : gain B A e P.t₁ ≤ P.N^A.κ := by
      refine u.trans ?_
      rw [Real.rpow_neg (by linarith : 0 ≤ P.N)] at q
      exact inv_le_of_inv_le₀ (by positivity) q.le
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos P.hN A.κ)
    rw [← Real.rpow_add P.hN]
    refine le_trans (Real.rpow_le_rpow_of_exponent_le n₁.le ?_) ((h.trans b).trans
      (mul_le_mul_of_nonneg_right v measureReal_nonneg))
    rw [neg_div]; linarith [l.gain]
  exact (Real.rpow_le_rpow_of_exponent_le n₁.le
    (show -Monitor.α₀ ≤ -4/(w.K:ℝ) by rw [neg_div]; linarith [l.gain,l.cap,
      (show 0 ≤ 4/(w.K:ℝ) by positivity)])).trans (h.trans (le_of_not_gt a))

lemma Dense.weight {e : Sym2 H.verts} (a₁ : Dense w B A H hn hc)
    (s : Dates.Ready cal A w.p Λ d M P) (l : Room w A) (m : e ∈ cyclic H.coe)
    (off : ¬Marks.marked B A.ψ (edge H hn hc e)) :
    (n:ℝ)^(-Monitor.α₀) ≤ Graph.values B A (labels hn hc) (embedEdge H e) := by
  have u := a₁ e m
  rw [← s.size] at u ⊢
  exact physical s.setup l off u

end
end CoulombR12.Plain
