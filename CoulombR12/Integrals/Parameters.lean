import CoulombR12.Returns.Selected
import CoulombR12.Integrals.Many
import CoulombR12.Integrals.Conditional

/-! One target class and one short lag for the entire prefix and fan test, fixed before sampling. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Integrals
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe
open Exceptional hiding high
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]
open Comparison
open CoulombR3.Section3.TreeVolume
variable {J : SimpleGraph V} {q : Sym2 V} {f : RoughPin} {V₀ : Set PhasePoint}
    {r₂ : ℕ} {v₀ : PhasePoint}
variable {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
    (facts : Facts A r₁ u₀ B) (strong : strongPin B T u₀ e)
open Rays Primitive
variable {ρ τ : ℝ}
variable {l : Level} {g : ℝ → R3}
variable {k : Fin n} (delta : r₁.δ' ≤ r₁.p.deltaStar) (term : Graph.Terminal r₁ D₀ Z n)
    (inj : Injective σ)
variable {ε M₁ D₁ : ℝ} {Q : Finset (Sym2 V)} {z₀ : PhasePoint}
    {anchor : (V → RoughPin) → Icc (-a) T} {Z₀ : Set ((V → RoughPin) × PhasePoint)}
    {match₀ : Matching J}
variable {τ₀ d₂ R₁ H₀ : ℝ} {flag : Bool} {tag : Sym2 V → Bool}
    (lim : ForceTree.Limits F A r₁ u₀ Λ C M₁ M K L n)
    (field : b.B = Window.canonical F.toDensity)
open ForceTree
variable {J₂ : SimpleGraph V} {hJ : Matching J} {h₂ : Matching J₂}
    {M₀ : ℕ} {B₀ P₀ : ℝ} {mode : Option Bool}
variable {Q₀ : Finset (Sym2 V)} {u₁ : PhasePoint} {K₀ K₁ r₃ : ℝ}
    {active : V → Prop} [DecidablePred active]
variable (q₁ : Both F S r₁ u₀ Λ c d D m M₁ M K L b J J₂ σ p hn hc x)
    (s₁ : Sample F S r₁ u₀ Λ c d D m M₁ M K L b J J₂ Q Q₀ anchor p u₁ hn hc x σ)
    (w : Witnesses F S r₁ u₀ Λ c d D m M₁ M K L n b J J₂ Q Q₀ anchor Z₀)
variable (laws : Laws b J active C K₀ r₀ F n ν μ)
    (use₀ : ∀ i, b.free s(v,y) i → active i) (onPath : s(v,y) ∈ Q₀)
    (whole : Laws b J (fun _ => True) C K₀ r₀ F n ν μ)
variable (mass : ∀ i, ν i univ ≤ ENNReal.ofReal K₁)
    (pay : Short.Estimates.{u} F S A r₁ u₀ c d D m C (Primitive.cap F C) (window F C)
      K₀ K₁ r₀ (region F C) n) (ma : Measurable anchor) (me : MeasurableSet Z₀)
    (ws : Witnesses F S r₁ u₀ Λ c d D m M₁ M K L n b J J₂ Q Q anchor Z₀)

lemma lift_rep (u : Represents F k₀ D₀ m) (g : D₀ ≤ D) {m' : ℕ} (q : m ≤ m') :
    Represents F k₀ D m' := by
  intro k hk B a b c d h r i p l
  obtain ⟨Y,v,e⟩ := u k hk B a b c d h r i p l
  have z : 0 ≤ B.N := (by norm_num : (0:ℝ) ≤ 3).trans B.hN3
  exact ⟨Y,Fan.enlarge g q ((Real.rpow_nonneg z _).trans l) v,e⟩

structure Parameters (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (c d D : ℝ) (m M₀ : ℕ)
    (G : ∀ n, Set (State n)) : Prop where
  cp : Fan.Layers F S c
  dp : 0 < d
  dl : d ≤ Local.localTime F.M
  dn : 0 < D
  rep : Represents F (bulkKStar r₁.β) D m
  target : Fan.TargetClass F (F.c₀+3*c) D m
  lag : 2*d ≤ Fan.sepLag F
  valid : ∀ n, (monitor F S c d D m n).Valid
  measurable : ∀ n, MeasurableSet (G n)
  prob : High F.extended (fun n y => y ∈ G n)
  fan : ∀ n y, y ∈ G n → Fan.AllPrefixes F u₀ r₁.C (monitor F S c d D m n) M₀ y

theorem parameters (F : FlowData a T) (h : Admissible W F.toDensity)
    (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (p : Initial.fineMark u₀.ψ) :
    ∃ (S : Threshold W (Initial.law F.extended)) (c d D : ℝ) (m M₀ : ℕ)
      (G : ∀ n, Set (State n)), Parameters F S r₁ u₀ c d D m M₀ G := by
  obtain ⟨M₀,S,c,D₀,m₀,lay,tg,fan⟩ := Fan.proposition_fan F h
  obtain ⟨D₁,m₁,p₁,r⟩ := Comparison.uniform F (bulkKStar r₁.β)
  let d := min (Local.localTime F.M) (Fan.sepLag F / 2)
  have dp : 0 < d := lt_min (Local.localTime_pos F.pos) (half_pos (Fan.sepLag_pos F))
  have dl : 2*d ≤ Fan.sepLag F := by
    linarith [show d ≤ Fan.sepLag F / 2 from min_le_right _ _]
  let D := max D₀ D₁
  let m := max m₀ m₁
  have dn : 0 < D := lt_of_lt_of_le p₁ (le_max_right _ _)
  obtain ⟨G,a,b,w⟩ := fan u₀ r₁.C (2*d) D m p r₁.hC (by positivity) dl
    (le_max_left _ _) (le_max_left _ _)
  refine ⟨S,c,d,D,m,M₀,G,lay,dp,min_le_left _ _,dn,
    lift_rep r (le_max_right _ _) (le_max_right _ _),
    tg.more (le_max_left _ _) (le_max_left _ _),dl,
    monitor_valid F S lay.cp dn.le d m,a,b,?_⟩
  intro n y i
  have v := w n y i
  unfold Fan.monitors at v
  rw [show 2*d/2 = d by ring] at v
  exact v

end
end CoulombR12.Integrals
