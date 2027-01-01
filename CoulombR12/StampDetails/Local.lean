import CoulombR12.StampDetails.Subsets

/-! Local rule and the high-degree allocation on every subcollection of incidences. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.StampDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type*} [DecidableEq V] {s : Finset V} {a b c : V} {t : V → ℝ}

def rule (s : Finset V) (t μ : V → ℝ) : Prop :=
  (s.card < 2 → ∀ w, μ w = 0) ∧
  (s.card = 2 → ∀ i j, i ∈ s → j ∈ s → i ≠ j → ∀ w ∈ s, μ w = |t i-t j|/2) ∧
  (3 ≤ s.card → ∃ a b c, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    t a ≤ t b ∧ t b ≤ t c ∧ ∀ w ∈ s, μ w = share t a b c w)

def valid (s : Finset V) (t μ : V → ℝ) (cost : ℝ) : Prop :=
  (∀ i, 0 ≤ μ i ∧ μ i ≤ 1) ∧ (∀ i, i ∉ s → μ i = 0) ∧
  (∑ i ∈ s, μ i = cost) ∧
  (∀ I : Finset V, I ⊆ s →
    (3 ≤ I.card → ((I.card:ℝ)-2) ≤ ∑ i ∈ I, μ i) ∧
    ∀ i j, i ∈ I → j ∈ I → i ≠ j → |t i-t j| ≤ ∑ w ∈ I, μ w)

lemma high (s : Finset V) (t : V → ℝ) (h : ∀ i, 0 ≤ t i ∧ t i ≤ 1)
    (hc : 3 ≤ s.card) :
    ∃ μ, rule s t μ ∧ valid s t μ ((s.card:ℝ)-2) := by
  obtain ⟨a,b,c,ha,hb,hc',ab,ac,bc,l,r⟩ := ordered s t hc
  let μ := fun w => if w ∈ s then share t a b c w else 0
  have eqn : ∀ w ∈ s, μ w = share t a b c w := fun w hw => by simp [μ,hw]
  refine ⟨μ,⟨by omega,by omega,fun _ => ⟨a,b,c,ha,hb,hc',ab,ac,bc,l,r,eqn⟩⟩,
    ?_,fun w hw => by simp [μ,hw],?_,?_⟩
  · intro w
    by_cases hw : w ∈ s
    · rw [eqn w hw]
      exact unit w l (h a).1 (h b).2
    · simp [μ,hw]
  · rw [Finset.sum_congr rfl eqn,total ab ac bc ha hb hc']
  · intro I hI
    have hl := subsets ab ac bc ha hb hc' h l r I hI
    have z : ∑ w ∈ I, μ w = ∑ w ∈ I, share t a b c w :=
      Finset.sum_congr rfl (fun w hw => eqn w (hI hw))
    simp only [z]
    exact ⟨fun _ => hl.1,hl.2⟩

lemma includes {i j : V} (hi : i ∈ s) (hj : j ∈ s) :
    ({i,j} : Finset V) ⊆ s := by
  intro x hx
  rw [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl <;> assumption

end
end CoulombR12.StampDetails
