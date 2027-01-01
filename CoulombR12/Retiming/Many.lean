import CoulombR12.Retiming.Speed
import CoulombR12.Retiming.Fibers
import CoulombR12.Integrals.UseCoarse

/-! Coarse bound for a high-rank event with a bounded set of paid block anchors. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Retiming
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR12.Route
variable {V : Type} [Fintype V] [DecidableEq V] {a T C : ℝ} {n : ℕ}
    {b : Frame V a T} {U : Frame.Pulses b C n}
    {x y i j : V} {p q : V → RoughPin} {z w : PhasePoint} {s t : Icc (-a) T}
    {M S : Finset V} {ν : V → Measure RoughPin}

variable {A B D : Schedule M} (d : Free U M)
    (e : b.edge x y) (mem : y ∈ M)
    (agree : ∀ p j, j ≠ y → A.time p j = B.time p j)

variable (r : Equivalent U A (Schedule.direct M) p q)
    {Q : Finset (Sym2 V)} {L R : ℝ} {Z : Set PhasePoint}

open Passages
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open Returns (Weights Threshold)
open Passages.Angles (Calibration)
variable {F : FlowData a T} {w₀ : Coordinates.Range} {u₀ : Graph.Settings}
    {P : GroupSystem n} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {x₀ : CoulombR3.Section4.Marginal.Free n} {σ : V → Fin n}
    {W : Weights} {s₀ : Threshold W (Initial.law F.extended)}
    {cal : Calibration F.base} {Λ : Finset ℝ} {K K₀ K₁ D₀ d₁ c r₀ : ℝ}
    {m M₀ r₁ k : ℕ} {μ : V → Measure R3} {E : Set (V → RoughPin)}
    {J J₀ : SimpleGraph V} {u₁ : PhasePoint} {Q₀ : Finset (Sym2 V)}
    {anchor : (V → RoughPin) → Icc (-a) T}
    {Z₀ : Set ((V → RoughPin) × PhasePoint)}
variable (clean₀ : avoid b M s(x,y))

variable {E' : Set (V → RoughPin)} {Z₁ : Set ((V → RoughPin) × PhasePoint)}
    {mode : Option Bool} {tag : Sym2 V → Bool} {H₁ H₂ H₃ H₄ : ℝ}


open Returns Integrals ForceTree Rays Comparison
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {J₂ : SimpleGraph V}
    (lim : Limits F cal w₀ u₀ Λ C H₁ H₂ H₃ H₄ n)
    (field : b.B = Window.canonical F.toDensity)
    (whole : Laws b J (fun _ => True) C K₀ 3 F n (net ν M a T (window F C)) μ)
    (ws : Witnesses F s₀ w₀ u₀ Λ c d₁ D₀ m H₁ H₂ H₃ H₄ n b J J₂ Q
      (remaining b S Q) anchor Z₁)
    (down : ∀ i ∈ M, 0 < b.G.dist b.root i)
    (weak : ∀ i ∈ M, b.ordinary J i)

variable [∀ i, IsFiniteMeasure (ν i)] [∀ i, IsProbabilityMeasure (μ i)]
    (pay : Short.Estimates.{0} F s₀ cal w₀ u₀ c d₁ D₀ m C (Primitive.cap F C) (window F C)
      K₀ K₁ 3 (region F C) n)
    (mass₀ : total (net ν M a T (window F C)) K₁)
    (ma : Measurable anchor) (me : MeasurableSet Z₀)
    (cover : Covers a T A Z₀ Z₁)
    (sub : M ⊆ S) (few : S.card ≤ 2*k)
    (kp : 1 ≤ b.G.edgeFinset.card)
    (n₁ : 1 ≤ (n:ℝ))
    (hr : 0 < r₁) (size : packK (2*(r₁+k)) M₀ ≤ Q.card)

include lim field whole ws down weak pay mass₀ ma me cover sub few kp n₁ hr size in
theorem many (P₀ : SimpleGraph V) (fan : FanPathBound P₀ M₀)
    (hc : ∀ e ∈ Q, IsPresentChord b.G b.tree P₀ e) :
    ((Measure.pi (gross ν M a T)).prod volume) Z₀ ≤ price F C K₁ n b.G.edgeFinset.card r₁ := by
  rcases Z₀.eq_empty_or_nonempty with h|h
  · rw [h,measure_empty]; exact bot_le
  have ne : Z₁.Nonempty := by
    obtain ⟨⟨p,z⟩,t⟩ := h
    exact ⟨_,(cover p z t).1⟩
  obtain ⟨mode,test⟩ := decide_paths pay.paths field pay.several P₀ hr fan hc few n₁ size (tags b J₂)
  obtain ⟨U,d,reg,bnd⟩ := pick lim field whole ws down weak ne mode
  have cp : 0 < Primitive.cap F C := by
    have w := (cap_size F lim.large).2
    unfold window at w
    linarith
  have fin := finite (ν:=ν) M a T (window F C)
  refine le_trans ?_ (pay_many F C _ pay.paths.free.cap kp (size_tree kp) r₁)
  refine fibers d (F.haT.trans F.hT) F.hT cp ma me (region_meas F C) cover reg
    (fun z u => (bnd z u).1) ?_
  intro z hz G m t
  refine test z (Short.lift U z) (net ν M a T (window F C)) μ mass₀ G m ?_
  have e : Free (Short.lift U z) M := ⟨d.down,d.weak⟩
  exact transfer (b:=Short.based b z) (Q:=Q) (mode:=mode)
    e t sub (bnd z hz).1 (bnd z hz).2

end
end CoulombR12.Retiming
