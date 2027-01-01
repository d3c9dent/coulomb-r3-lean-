import CoulombR12.Comparison.Diameter

/-! The original bridge error is small enough to discard negative dates after the velocity exclusion. Hard pins use their own signed support. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Comparison
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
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

variable (w : Check F S c d D C n)
  (h : Stopped F r₁ u₀ D₀ Z Λ (monitor F S c d D m n) hn hc x)

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

theorem early (q : Sizes P a C N) (cn : 0 ≤ C) {e : RoughPin}
    (l : -a ≤ e.1) (j : Bridge C N e) : Jump.early (roughDelta N) e := by
  right
  intro e₀
  obtain ⟨x,y,k,g,f⟩ := j e₀
  have b : |e.1| ≤ a := by rw [abs_of_neg e₀]; linarith
  have m : N^(-(1/5:ℝ)) ≤ N^(-(1/10:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le q.one (by norm_num)
  have nn := zero_le_one.trans q.one
  have c := mul_le_mul_of_nonneg_left m cn
  have l := mul_le_mul_of_nonneg_left f (abs_nonneg e.1)
  have z := mul_le_mul_of_nonneg_right b (show 0 ≤ C*N^(-(1/10:ℝ)) by positivity)
  have r := q.shear
  unfold error at r
  norm_num at *
  linarith

theorem signed_pin (q : Sizes F.toDensity a C n) (cn : 0 ≤ C) (U : Frame.Pulses b C n)
    (t : b.free s(v,y) z) (a₁ : p z ∈ U.valid z)
    (l : -a ≤ (p z).1) (g : b.ordinary U.H z → Bridge C n (p z)) :
    Jump.early (roughDelta n) (p z) := by
  by_cases r : b.ordinary U.H z
  · exact early q cn l (g r)
  obtain ⟨_,w,_⟩ := t
  have k : U.H.Adj (treeParent b.G b.tree b.root z w) z :=
    not_not.mp (fun j => r fun _ => j)
  have i := (U.hard _ _ ⟨w,rfl,k⟩ _ a₁).1
  by_cases m : (p z).1 ≤ 0
  · exact .inl ⟨i.1,m⟩
  exact .inr (fun l => (m l.le).elim)


end
end CoulombR12.Comparison
