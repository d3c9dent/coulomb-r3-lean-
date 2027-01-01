import CoulombR12.CycleIntegral.Cover

/-! The scale on an individual gap may be smaller than the span by the squared circuit length. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleIntegral
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong CycleTime CycleSum CycleSpeed
open CoulombR3.Section2.Background
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}
open Returns.Chart (Twin Dates gap record record_of_hit record_meas record_finite)
variable {D B η κ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ} {z : Twin}
variable {l h b w f v : V} {m J A L D₁ δ : ℝ}
variable {Z : V → Motion} {p q J : V → ℝ} {G E : Set (V → ℝ)} {k : V}
  {Y M x₀ y₀ : ℝ}
variable {x : V → ℝ} {e g b₁ b₂ b₃ b₄ : V} {U W₁ Q : ℝ}

def cut (V : Type) [Fintype V] (D : ℝ) := D / count V^2
def inflate (V : Type) [Fintype V] (C : ℝ) := C * count V^2

structure Plan (a T C D : ℝ) (K : Set PhasePoint) (p q : V → ℝ) (G : Set (V → ℝ)) : Prop where
  cp : 1 ≤ C
  dp : 0 < D
  pp : ∀ i, 0 < p i
  qp : ∀ i, 0 < q i
  km : MeasurableSet K
  m : MeasurableSet G
  date : ∀ t ∈ G, ∀ b, t b ∈ Icc (-a) T
  span : ∀ t ∈ G, ∀ i j, |t i-t j| ≤ C*D

def orbits (F : FlowData a T) (A : V → Force T) (b : V) := orbit F.toDensity (A b)
lemma raised (c : Circuit V) (cp : 1 ≤ C) : 4 ≤ inflate V C := by
  have t := card c
  unfold inflate
  nlinarith [mul_le_mul_of_nonneg_right cp (sq_nonneg (count V))]

lemma cut_id (c : Circuit V) (D : ℝ) : count V^2 * cut V D = D := by
  have p : 0 < count V := by linarith [card c]
  unfold cut
  field_simp

lemma Plan.ready (a₀ : Plan a T C D K p q G) (F : FlowData a T) (c : Circuit V)
    (A : V → Force T) (jp : ∀ i, 0 < J i)
    (t : ∀ i, ∃ X, (∀ s ∈ G, (s i,s (c.after i)) ∈ X) ∧
      Tariff K (orbits F A i) (p i) (q i) (p (c.after i)) (q (c.after i)) (inflate V C) (J i) X) :
    CycleTime.Ready c K (orbits F A) p q J (cut V D) (inflate V C) G := by
  have p : 0 < count V := by linarith [card c]
  have dp := a₀.dp
  refine ⟨by linarith [raised c a₀.cp],by unfold cut;positivity,jp,a₀.pp,a₀.qp,a₀.km,
    fun b => orbit_m _ _,a₀.m,fun s h i b => orbit_vol _ _ (a₀.date s h i).2,?_,?_,t⟩
  · intro s h i j
    rw [abs_le]
    obtain ⟨l,u⟩ := a₀.date s h i
    obtain ⟨l',u'⟩ := a₀.date s h j
    constructor <;> linarith [F.haT,F.hT]
  intro s h i j
  rw [inflate,mul_assoc,cut_id c]
  exact a₀.span s h i j

def amount (V : Type) [Fintype V] (Q D C M : ℝ) :=
  CycleSpeed.cap (Fintype.card V) Q (cut V D) (inflate V C) M

lemma gross (c : Circuit V) (a₀ : CycleTime.Ready c K Z p q J (cut V D) (inflate V C) G)
    (cp : 1 ≤ C) (qp : 1 ≤ Q) (l : ∀ b, q b ≤ Q) (mp : 0 < M)
    (joint : ∀ i j, j ≠ i → J i * J j ≤ M^2) (lo : ∀ t ∈ G, ∃ i j, D ≤ |t i-t j|) :
    bill c K Z p q G ≤ ENNReal.ofReal (mult V (amount V Q D C M) 1) :=
  basic a₀ (limit a₀ qp l mp joint) (raised c cp) (by rwa [cut_id c])

end
end CoulombR12.CycleIntegral
