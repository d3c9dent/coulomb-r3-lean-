import CoulombR12.ForceGap.Uniform

/-! Recombine the single mutual force with the remainder on each end of an edge. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ForceGap
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z₅ : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Returns (Weights Threshold returnCondition)
open Comparison (monitor)
open Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}
open VelocityTest (name)
open Passages.Individual (Isolated)
open Monitor (Stopped Targets)
open CoulombR3.Section4.Marginal (Free)
open Reduction (labels_inverse card_edges mono_edges sparse_loss)
variable {w₀ : Targets} {x₀ : Free n} {e f : LocalEdge P} {δ γ : ℝ} {I J : Full n}
    (tr : Stopped F w A D Z Λ w₀ hn hc x₀)
open Flight (adjusted)
open Monitor (α₀)
open CoulombR12.Tree (μ₁)
open Interior (marks)
open Admission (ready Active)
open Seeds (Compatible Test)
open IntervalMarks (Rich)
open IntervalRemaining (Sparse)
open IntervalVolume (Plain)
open Allocation (Issued)
open IntervalPool (limit)
variable {obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X}
    {x₁ : X} (ep : 0 < η) (caps : 4*w.α < min A.κ (10*A.a))
    (fresh : 4*w.α ≤ α₀)

open CoulombR3.Section2.Background
open Passages.Individual (signal g)
open Marks (raw wide)
open Restoration (single one_cont)
variable {N q W₀ ψ Ω C₀ L₀ t₀ : ℝ} {B : VlasovBackground}

def rate (B : VlasovBackground) (w : Coordinates.Range) :=
  Marks.constant B w.β + bulkTraceConst B w.β

theorem single_pay (p : Physical P) (e : LocalEdge P)
    (side : (i = e.left ∧ l = e.right) ∨ (i = e.right ∧ l = e.left))
    (hs : s ∈ Icc 0 P.t₁) (ht : t ∈ Icc 0 P.t₁) :
    ‖∫ u in s..t, single P i l u‖ ≤ Repeat.impulse P.N P.t₁ (Repeat.radius e) := by
  have a := (one_cont p i l).integrableOn_compact (μ:=volume) isCompact_Icc
  have m := cost_on (uIcc_subset_Icc hs ht) measurableSet_Icc a a.norm (fun _ _ => le_rfl)
  change _ ≤ ∫ u in Icc 0 P.t₁, ‖single P i l u‖ at m
  refine m.trans_eq ?_
  unfold Repeat.impulse
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  change ‖single P i l u‖ = (P.N*Repeat.radius e u^2)⁻¹
  rw [Restoration.single,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹),
    norm_coulombK,p.size,mul_inv]
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  rw [Restoration.edgeX,norm_sub_rev]
  rfl

variable (p : Restore.Actual B P) (fees : Control B w A τ P)
    (ext : Marks.low e B.T A.Tbar A.A δ) (dp : 0 ≤ δ) (qp : 0 < q) (qu : q ≤ 1)
    (paid : q * Marks.weight e B.T A.Tbar A.A ≤ P.N^δ)

include p fees dp ext qp qu paid in
lemma force (side : (i = e.left ∧ l = e.right) ∨ (i = e.right ∧ l = e.left))
    (ht : t ∈ Icc 0 P.t₁) :
    ‖Restore.unpaid B P i t‖ ≤ rate B w * wide P.N (δ/2+τ) q := by
  have ne : i ≠ l := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e.property.2.2
    exact e.property.2.2.symm
  have g₁ : ‖g B P i l t‖ ≤ signal B e P.t₁ := by
    obtain ⟨_,_,_,_,_,sys⟩ := p.sys
    have m := (Individual.signal_le sys e p.ph.nn le_rfl).mp (le_refl _) t ht t ht
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans m
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans m
  have a := Restore.from_zero p (by simpa using ne : i ∉ ({l} : Finset (Fin n))) ht
  rw [Finset.sum_singleton] at a
  refine (norm_le_norm_sub_add _ (∫ u in (0:ℝ)..t, single P i l u)).trans ?_
  rw [a,rate,add_mul]
  exact add_le_add (g₁.trans ((fees.external e δ dp ext).trans (mul_le_mul_of_nonneg_left
    (Marks.split P.hN qp qu) (Marks.const_pos B w.β).le)))
    ((single_pay p.ph e side ⟨le_rfl,p.ph.nn⟩ ht).trans (fees.direct e q δ qp paid))

end
end CoulombR12.ForceGap
