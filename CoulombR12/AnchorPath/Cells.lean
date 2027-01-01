import CoulombR12.AnchorPath.Isolated

/-! The calibrated main pair spends at most a constant times r at separation at most Qr. Its total mutual impulse is uniformly bounded. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.AnchorPath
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
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Restoration (R Rp err distE)
open Restore (untouched Actual restFee)
open VelocityPath (Smooth errorFee gap)
open IntervalRemaining (Sparse)
open VelocityTest (code)
open Specification (Core)
variable {h : Anchor.Mount a₀} {u₀ u₁ : a₀.J.verts}
open Specification (twig Seat)
open Spread (actualLayout name_local loose)
open WindowTest (Ring)
variable {x₀ y₀ z₀ : a₀.J.verts} {U : Set a₀.J.verts}
open ChordFlight (Light)
open CoulombR3.Section4.Marginal (Free)
open TreeVolume (here spanR)
open Restoration (single one_cont)
open scoped Interval
variable {x₁ : Free n} {w₀ : Monitor.Targets} {J₀ m₁ : ℕ} {G : SimpleGraph (Fin n)}
    {s₀ t₀ u r D₁ C₁ Y B₁ : ℝ} {I₀ : Full n} {e : LocalEdge P}
    {B : VlasovBackground}

def width (cal : Calibration B) := (Pruning.cells B:ℝ) * (2*(cal.c/2)⁻¹)

lemma width_nn (cal : Calibration B) : 0 ≤ width cal := by
  unfold width
  positivity [cal.cp]

lemma Pair.thin (p : Pair cal P i l Y) :
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E ≤ ENNReal.ofReal (width cal * r) ∧
      ∀ t ∈ Icc 0 P.t₁, P.r i l t ≤ Y*r → t ∈ E := by
  have q := p.localLaw.law
  have u (k : ℕ) := on_cell q.toTrace q.low q.cu q.cp
    (E:=Icc 0 P.t₁) (p:=0) (Subset.refl _) (fun t h => (q.pos t h).le) k
  choose τ _ ok using u
  let K := Finset.range (Pruning.cells F.base)
  let d := (cal.c/2)⁻¹ * r
  let A (k : ℕ) := Icc (τ k-d) (τ k+d)
  refine ⟨⋃ k ∈ K, A k, K.measurableSet_biUnion (fun _ _ => measurableSet_Icc),?_,?_⟩
  · have b (k : ℕ) : volume (A k) ≤ ENNReal.ofReal (2*d) := by
      unfold A
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine (measure_biUnion_finset_le K A).trans ((Finset.sum_le_sum (fun i _ => b i)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [show K.card = Pruning.cells F.base by simp [K],width]
    exact le_of_eq (by unfold d; ring)
  intro t ht h
  obtain ⟨k,m,g⟩ := cover q.st q.lp ht
  refine mem_biUnion m ?_
  have v := (ok k t ⟨ht,g⟩).trans h
  rw [zero_add,mul_left_comm] at v
  have y := (mul_le_mul_iff_right₀ q.speed).mp v
  have e : |t-τ k| ≤ d := (le_inv_mul_iff₀ (half_pos q.cp)).mpr y
  exact ⟨by linarith only [(abs_le.mp e).1],by linarith only [(abs_le.mp e).2]⟩

lemma Pair.impulse (p : Pair cal P i l Y) :
    (∫ t in Icc 0 P.t₁, ‖single P i l t‖) ≤ Centres.kick cal := by
  have eq : (fun t => ‖single P i l t‖) = fun t => ((n:ℝ)*P.r i l t^2)⁻¹ := by
    funext t
    rw [Restoration.single,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹),norm_coulombK,
      mul_inv]
    rfl
  rw [eq]
  exact p.localLaw.bound.trans (mul_le_of_le_one_right (Centres.kick_pos cal).le p.small)

end
end CoulombR12.AnchorPath
