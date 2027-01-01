import CoulombR12.DoubleLaunch.Tracking

/-! Measured cover by two small exceptions and a fixed closed hit event, using a cofinal family of prefixes. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DoubleLaunch
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
open Comparison (monitor Check Represents Grouped region)
open LaunchTest (fine tolerance)
attribute [local irreducible] Density.move
variable {n k m : ℕ} {a T D R C L N c s t r d ℓ κ K α β γ : ℝ}
    {F : FlowData a T} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
    {P : GroupSystem n} {w : Coordinates.Range} {A : Graph.Settings}
    {Λ : Finset ℝ} {D₀ Z : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {H : SimpleGraph (Fin n)} {i j : Fin n}
    {chk : Check F S c d D 0 n}
open ChordData (sharp floorV)
open TreeVolume (here spanR)
open VelocityPath (Smooth errorFee)
open ChordFlight (fee fee₀ Near)
variable {cal : Passages.Angles.Calibration F.base} {b l : ℕ} {χ : ℝ}
    {Q : GroupSystem n} {o : Fin n} {e : RoughPin} {y : PhasePoint}
    {V : ℝ → R3} {X : ℝ → PhasePoint}
open FineGate (Sizes Fit far margin margin₂)
open Passages.Angles (Calibration)
open ChordData (Pin Close)
variable {Y : ℝ → PhasePoint} {μ ν : Measure R3} {U : Set (RoughPin × RoughPin)}
    {z : Fin n} {f : RoughPin} {u : ℝ}
    {line : Bool} {G : Density T}

def pay (a T R K N : ℝ) :=
  let c := ENNReal.ofReal (Route.toll a T R*ChordData.slow N)
  let y := ENNReal.ofReal (Route.mass a T R)
  c*y + y*c + ENNReal.ofReal (K*(far N)^(0.01:ℝ))

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma radius (a T : ℝ) (rp : 0 < R) (μ : Measure R3) [IsProbabilityMeasure μ] :
    ∀ᵐ e ∂FreePin.ref a T R μ, ‖e.2.2‖ ≤ R := by
  have := Fork.velocity_finite rp
  have h : ∀ᵐ u ∂roughPinVelocityLaw R, ‖u‖ ≤ R := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    exact (ae_restrict_mem measurableSet_closedBall).mono fun u e => mem_closedBall_zero_iff.mp e
  have j : ∀ᵐ e ∂μ.prod (roughPinVelocityLaw R), ‖e.2‖ ≤ R :=
    Measure.quasiMeasurePreserving_snd.ae h
  exact Measure.quasiMeasurePreserving_snd.ae j

variable (pn : Sizes F w Z α k b l n)
    (f₀ : U → GroupSystem n)
    (h : ∀ e : U, Trace line w cal α i j z o (f₀ e) e.val.1 e.val.2)
    (g : ∀ e v : U, Triangle.common (f₀ e) (f₀ v) z o)

include pn h g in
theorem measure (rp : 0 < R) (k₀ : Estimate F (AnchorPath.cost w cal) R K) (t : far n ≤ T) :
    ((FreePin.ref a T R μ).prod (FreePin.ref a T R ν)) U ≤ pay a T R K n := by
  have := Route.ref_finite rp a T μ
  have := Route.ref_finite rp a T ν
  apply ChordFlight.past _ _ (fun e => (f₀ e).t₁)
  intro v
  obtain ⟨X,u,ux⟩ := (h v).base
  obtain ⟨Y,y,uy⟩ := (h v).tip
  let B := hit line F.toDensity X Y R (far n)
  let H := (FreePin.ref a T R μ).prod (FreePin.ref a T R ν)
  have r₀ : ∀ᵐ e ∂H, ‖e.1.2.2‖ ≤ R :=
    Measure.quasiMeasurePreserving_fst.ae (radius a T rp μ)
  have r₁ : ∀ᵐ e ∂H, ‖e.2.2.2‖ ≤ R :=
    Measure.quasiMeasurePreserving_snd.ae (radius a T rp ν)
  have sub : {e | ∃ j : U, j.val = e ∧ (f₀ j).t₁ ≤ (f₀ v).t₁} ≤ᵐ[H]
      ((Triangle.cut n ×ˢ univ) ∪ (univ ×ˢ Triangle.cut n)) ∪ B := by
    filter_upwards [r₀,r₁] with e i₀ i₁
    rintro ⟨q,rfl,d⟩
    by_cases p : q.val.1 ∈ Triangle.cut n
    · exact .inl (.inl ⟨p,trivial⟩)
    by_cases m : q.val.2 ∈ Triangle.cut n
    · exact .inl (.inr ⟨trivial,m⟩)
    exact .inr (meets pn (h q) (agrees pn d (g q v).1 ux)
      (agrees pn d (g q v).2 uy) p m i₀ i₁)
  have nd := zero_lt_one.trans_le pn.nn
  have s := (Primitive.center F).1.trans F.origin.2
  have early := Route.early_cost s rp (ChordData.slow_pos nd)
    (Real.rpow_le_one_of_one_le_of_nonpos pn.nn (by norm_num))
  have ticket := k₀ line u y μ ν inferInstance inferInstance (far n)
    (Real.rpow_pos_of_pos nd _) (Real.rpow_le_one_of_one_le_of_nonpos pn.nn (by norm_num)) t
  refine (measure_mono_ae sub).trans ((measure_union_le ..).trans
    (add_le_add ((measure_union_le ..).trans ?_) ticket))
  unfold H
  rw [Measure.prod_prod,Measure.prod_prod]
  exact add_le_add (mul_le_mul' (early μ) (Route.ref_cost s rp ν))
    (mul_le_mul' (Route.ref_cost s rp μ) (early ν))

end
end CoulombR12.DoubleLaunch
