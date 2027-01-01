import CoulombR12.ShortRank.Price

/-! R12 short-cover version of ATG LedgerCharge. All edge integration domains retain their chosen cover interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ShortRank
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles SimpleGraph Section2.Sync
open TreeVolume hiding scale
open scoped Interval ContDiff
open TwoChords TwoChords.CoreGraph Lag FirstEquality
open CoulombR12.CoverCuts (Splits Along)
set_option linter.unusedSectionVars false
variable {B : ExtendedBackground} {L : RoughSpatialField}
variable {V : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
    {x y z u v : V} {S T A : Finset V} {e f : Sym2 V} {E : Finset (Sym2 V)}
    {s t a b c p q r d C R K Q : ℝ} {J : Set ℝ} {n k : ℕ}
    {X Y Z : ℝ → PhasePoint} {H : V → ℝ → PhasePoint}
    {P P' : V → PhasePoint} {z₀ : PhasePoint} {α β γ : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω]

variable {M : Model V} {L₁ : Scene B V}

namespace Model

variable {φ χ ψ : (V → PhasePoint) → ℝ≥0∞}

def sugar (M : Model V) (L₁ : Scene B V) (u v : V) (J : Set ℝ) (d : ℝ) (P : V → PhasePoint) :=
  ENNReal.ofReal M.b * peak (J ∩ Kick.span B) M.b d (L₁.lines P u) (L₁.lines P v)

lemma sugar_swap (M : Model V) (L₁ : Scene B V) (u v : V) (J : Set ℝ) (d : ℝ) :
    M.sugar L₁ u v J d = M.sugar L₁ v u J d := by
  funext P
  rw [sugar,peak,BTest_comm]
  rfl

def Charge (M : Model V) (L₁ : Scene B V) (G : SimpleGraph V) (S : Finset V) (φ : (V → PhasePoint) → ℝ≥0∞) :=
  φ = 1 ∨ ∃ u v J d, u ≠ v ∧ 0 < d ∧ (u ∈ S ∨ v ∈ S) ∧ Along M.tag G S J u v ∧ φ = M.sugar L₁ u v J d

lemma Charge.one (M : Model V) (L₁ : Scene B V) (G : SimpleGraph V) (S : Finset V) :
    M.Charge L₁ G S 1 := .inl rfl

lemma Charge.meas (h : M.Charge L₁ G S φ) : Measurable φ := by
  rcases h with rfl|⟨u,v,J,d,_,_,_,_,rfl⟩
  · exact measurable_one
  have h₁ := family L₁ u
  have h₂ := family L₁ v
  have m : Measurable fun w : (V → PhasePoint) × ℝ =>
      BIntegrand d (fun t => (L₁.lines w.1 u t).1) (fun t => (L₁.lines w.1 v t).1) w.2 :=
    ((measurable_const.add (h₁.fst.sub h₂.fst).norm).pow_const 2).inv.ennreal_ofReal
  exact measurable_const.mul (measurable_const.mul m.lintegral_prod_right')

lemma Charge.empty (h : M.Charge L₁ G ∅ φ) : φ = 1 := by
  rcases h with eq|⟨u,v,_,d,_,_,m,_,_⟩
  · exact eq
  simp at m

lemma Charge.at_vertex (h : M.Charge L₁ G S φ) (hx : x ∈ S) (e : G.Adj x y) (d₀ : G.degree x = 1) :
    (M.Charge L₁ (G.deleteIncidenceSet x) (S.erase x) φ ∧ ∀ P z₀, φ (update P x z₀) = φ P) ∨
    ∃ v d, x ≠ v ∧ 0 < d ∧ φ = M.sugar L₁ x v (M.tag s(x,y)) d := by
  rcases h with e|⟨u,v,J,d,n,p,m,w,eq⟩
  · subst φ; exact .inl ⟨Charge.one ..,fun _ _ => rfl⟩
  by_cases a : u = x
  · subst u
    rw [w.incident hx e d₀ n]
    exact .inr ⟨v,d,n,p,eq⟩
  by_cases b : v = x
  · subst v
    rw [w.symm.incident hx e d₀ n.symm]
    exact .inr ⟨u,d,n.symm,p,eq.trans (sugar_swap ..)⟩
  subst φ
  exact .inl ⟨.inr ⟨_,_,_,_,n,p,m.imp (fun i => Finset.mem_erase.mpr ⟨a,i⟩)
      (fun i => Finset.mem_erase.mpr ⟨b,i⟩),w.erase hx e d₀ a b,rfl⟩,
    fun _ _ => by rw [sugar,lines_ne a,lines_ne b];rfl⟩

def residual (M : Model V) (L₁ : Scene B V) (S : Finset V) (x u v : V) :
    (V → PhasePoint) → ℝ≥0∞ :=
  if u ∈ S ∨ v ∈ S then M.sugar L₁ u v (M.tag s(x,u)) (M.rad x u v) else 1

lemma residual_charge (M : Model V) (L₁ : Scene B V) (S : Finset V)
    (x : V) (n : u ≠ v) (w : Along M.tag G S (M.tag s(x,u)) u v) : M.Charge L₁ G S (M.residual L₁ S x u v) := by
  unfold residual
  split
  · exact .inr ⟨_,_,_,_,n,M.rad_pos ..,by assumption,w,rfl⟩
  exact Charge.one ..

lemma residual_indep (M : Model V) (L₁ : Scene B V) (S : Finset V)
    (x : V) (m : u ≠ y) (n : v ≠ y) :
    M.residual L₁ S x u v (update P y z₀) = M.residual L₁ (S.erase y) x u v P := by
  simp only [residual,Finset.mem_erase,ne_eq,m,n,not_false_eq_true,true_and]
  split
  · rw [sugar,lines_ne m,lines_ne n]; rfl
  · rfl

end Model

end
end CoulombR12.ShortRank
