import CoulombR12.Monitor.Observe

/-! Any uniform decay bound for measurable stopped samples can be
used on the actual product sample. Extra initial restrictions are
permitted if they themselves hold with high probability. -/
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

open FirstEquality
open Stop (Gauge Detect Pairs asEdge fixed_pair)
variable {Q₀ : Free n → GroupSystem n} {e₀ : (x : Free n) → LocalEdge (Q₀ x)}
    {t₀ : Free n → ℝ} {ℓ : ℝ}

variable {S : Set (State n)} {h : Survey F u Q₀} {R : h.Record r₁ D Z Λ w}


open Stop (Decay)

variable {w₀ : ℕ → Targets}

def Charge (F : FlowData a T) (r : Coordinates.Range) (u : Graph.Settings)
    (D Z : ℝ) (Λ : Finset ℝ) (w₀ : ℕ → Targets) (b : ℝ)
    (E : ∀ n, State n → Prop)
    (test : ∀ {n : ℕ} {S : Set (State n)}, Observation F r u D Z Λ (w₀ n) b S → S → Prop) : Prop :=
  ∃ cost : ℕ → ℝ≥0∞, Decay cost ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {S : Set (State n)} (o : Observation F r u D Z Λ (w₀ n) b S), (∀ y ∈ S, E n y) →
      samples F.extended (Fin n) (Subtype.val '' {x | test o x}) ≤ cost n

namespace Charge
variable {E : ∀ n, State n → Prop}
variable {f g : ∀ {n : ℕ} {S : Set (State n)}, Observation F r₁ u D Z Λ (w₀ n) b S → S → Prop}

lemma add (a : Charge F r₁ u D Z Λ w₀ b E f) (c : Charge F r₁ u D Z Λ w₀ b E g) :
    Charge F r₁ u D Z Λ w₀ b E (fun o x => f o x ∨ g o x) := by
  obtain ⟨p,h,l⟩ := a
  obtain ⟨q,k,v⟩ := c
  refine ⟨_,h.add k,?_⟩
  filter_upwards [l,v] with n a d S o e
  have r : {x | f o x ∨ g o x} = {x | f o x} ∪ {x | g o x} := rfl
  rw [r,image_union]
  exact (measure_union_le ..).trans (add_le_add (a o e) (d o e))

theorem paid (a : Charge F r₁ u D Z Λ w₀ b E Observation.hit)
    (base : High F.extended (fun _ => Entry F r₁ u b))
    (extra : High F.extended E) (hw : ∀ᶠ n in atTop, (w₀ n).Valid) (ub : u.Tbar ≤ T) (fl : Scales.Floor r₁ b) :
    High F.extended (fun _ => Strong.complete F.extended r₁ u D Z Λ) := by
  obtain ⟨p,h,l⟩ := a
  let G := fun n y => Entry F r₁ u b (n:=n) y ∧ E n y
  have k : High F.extended (fun n y => y ∈ High.domain F.extended G n) := (base.both extra).full
  unfold High at *
  refine (k.add h).mono ?_
  filter_upwards [l,eventually_ge_atTop 3,hw] with n c hn v
  let S := High.domain F.extended G n
  obtain ⟨o⟩ := observe (S:=S) High.dom_meas (fun x => (High.valid x.property).1)
    v ub fl hn D Z Λ
  have d : {y : State n | ¬Strong.complete F.extended r₁ u D Z Λ y} ⊆ Sᶜ ∪ o.event := by
    intro y m
    by_cases a : y ∈ S
    · exact Or.inr (by_contra fun e => m (o.done ⟨y,a⟩ e))
    exact Or.inl a
  exact (measure_mono d).trans ((measure_union_le ..).trans
    (add_le_add le_rfl (c o (fun _ z => (High.valid z).2))))

end Charge

end
end CoulombR12.Monitor
