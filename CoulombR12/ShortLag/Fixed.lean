import CoulombR12.ShortLag.First

/-! Localization of ATG LagFixed to times separated by at most the local flow time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ShortLag
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Lag
open VelocityTest hiding slice
open TreeVolume hiding slice
open scoped ContDiff Interval
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {s d : Finset V} {i j k l x y z u v : V}
    {X : Type} [MeasurableSpace X] {μ : V → Measure X} [∀ i, SigmaFinite (μ i)]
    {a b t r R C Q D m U W : ℝ} {K M : ℝ≥0∞} {n : ℕ}
    {B : ExtendedBackground} {L : RoughSpatialField}

open Kick
variable {c : Circuit V} {p q τ : V → ℝ} {P P' : V → PhasePoint}
    {Z Z' : PhasePoint} {F : V → V} {u₀ v₀ x₀ : R3}

variable (g : Scales C p q) (hr : 0 ≤ R) (ok : ∀ i, τ i ∈ Kick.span B)
    (d₁ : 0 < gap c τ i)

include g d₁ hr ok in
theorem fixed_volume (data : ShortTwo.Preserves B L)
    (short : ∀ x y, |τ x-τ y| ≤ Local.localTime L.lip)
    (maxi : ∀ i, q i ≤ Q) (top : ∃ i, q i = Q) :
    volume (touch B L c C R p q τ) ≤
      ENNReal.ofReal (firstPrice c C p τ i) * ENNReal.ofReal ((width c q i / Q)^3) *
      ENNReal.ofReal (content R R) * ∏ k ∈ c.trail i, ENNReal.ofReal (rate B L C p q k) := by
  have qp := (g.vel i).trans_le (maxi _)
  obtain ⟨j,h,d⟩ := pick_edge (maxi i) (maxi (c.after i)) top
  obtain ⟨m,u⟩ := slice_mp (c:=c) (C:=C) (R:=R) (p:=p) (q:=q) (τ:=τ) i data
  let S := Lag.region B L C R c i p q
  have ne := (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1
  rw [u]
  refine (charge_pair (fun _ => volume) m ne S (fun _ => region_m _)
    (fun p t k l _ => fits_box g t k l) (first_price g ok d₁ data short)
    (second_price g h qp d)).trans_eq ?_
  have v : (∏ k ∈ c.trail i, ENNReal.ofReal (rate B L C p q k)) =
      ∏ k ∈ c.trail i, volume (S k) :=
    Finset.prod_congr rfl fun k l => (rate_eq g _ (Finset.mem_erase.mp l).1).symm
  rw [v, ←rate_eq (B:=B) (L:=L) (R:=R) g j (Finset.mem_erase.mp h).1]
  have y : c.after i ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨c.after_ne i,Finset.mem_univ _⟩
  have z : volume (S (c.after i)) = ENNReal.ofReal (content R R) := by
    simp only [S,Lag.region,ite_true];exact box_eq hr hr
  rw [←z,Circuit.trail]
  have w {x} (hx : x ∈ Finset.univ.erase i) :=
    Finset.mul_prod_erase (Finset.univ.erase i) (fun k => volume (S k)) hx
  have e := (w (Finset.mem_erase.mp h).2).trans (w y).symm
  change _ * (volume (S j) * _) * _ = _
  rw [mul_comm (volume (S j)),←mul_assoc,mul_assoc _ (volume (S j)),e]
  ring

end
end CoulombR12.ShortLag
