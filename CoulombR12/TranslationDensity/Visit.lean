import CoulombR12.TranslationDensity.Mass

/-! For the exact upper measure the preimages and visit are imposed directly as a set. Both choices of the forced endpoint are covered. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.TranslationDensity
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 MeasuredDetails
open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section2.Background
open Passages Returns
open KeplerVolume (Sample clock)
open TreeVolume (pre)
open DatedForce (data launch phases arrange)
open Returns.Chart (gap multiplier)
variable {T a t p q Q d N A v C : ℝ} {P : Density T} {H : Force T}
    {K : Set PhasePoint} {o : Bool} {x y u z : R3}

open DatedForce (Visit Speed delay delay_pos divide folded)
open RelativeDate (Test occupancy)
open Returns.Chart (one_extra_dates multiplier_pos multiplier_le)
attribute [local irreducible] Density.move Force.go
variable {D R B τ c U J L δ : ℝ} {n : ℕ} {W : Weights} {μ : Measure PhasePoint}
  {F : FlowData a T}

open OrdinaryCost (nearby)
variable {S : Threshold W (Initial.law F.extended)}

def event (P : Density T) (H : Force T) (o : Bool) (K : Set PhasePoint) (d q : ℝ) :=
  {X : Sample | (launched P H o X).1 ∈ K ∧ (launched P H o X).2 ∈ K ∧
    ∃ r ∈ Icc 0 T, d ≤ |r-X.2.1| ∧ gap P H 0 (launched P H o X) r ≤ q}

theorem visit (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (ret : returnCondition W F.toDensity) (dp : 0 < d) (cp : 1 ≤ C)
    (ap : 0 ≤ A) (rp : 0 < R) (tp : 0 < τ) (dl : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (H : Force T) (o : Bool) (p q Q : ℝ), 0 < p → 0 < Q → Q ≤ R → p ≤ C*Q →
        (n:ℝ)^(-δ) ≤ q → H.cost ≤ C*Q →
      volume.withDensity (density T R A C p Q)
        (event F.toDensity H o (nearby F S τ n) d q) ≤
          ENNReal.ofReal (M * (n:ℝ)^τ * q^2 * (1+H.cost/q)^((3:ℝ)/2)) := by
  obtain ⟨M,m,tail⟩ := measured F S ret dp cp ap rp tp dl
  refine ⟨M,m,?_⟩
  filter_upwards [tail] with n b H o p q Q pp qp qr pq l u
  rw [apply,← smul_eq_mul,← smul_apply,← withDensity_const]
  refine (b H o p q Q pp qp qr pq l u _ _ measurable_const
    (fun _ _ => le_rfl) ?_ ?_).2
  · exact fun _ m => ⟨m.2.1.1,m.2.1.2.1⟩
  rintro X ⟨⟨f,g,h⟩,_,t,i,j⟩
  rw [norm_sub_rev] at j
  exact ⟨t,i,j,f,g,h⟩

end
end CoulombR12.TranslationDensity
