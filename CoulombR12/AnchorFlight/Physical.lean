import CoulombR12.AnchorFlight.Estimate
import CoulombR12.Moments.Pin

/-! Derive isolation, the speed floor and both unmarked height bounds directly from the R12 stopped data. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval ContDiff
open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open CoulombR3.Section2.Particles Section2.Sync Diagonal Orbit Coordinates PinMoment
open TreeVolume TreeVolume.Kick
open Passages (Profile)
open Passages.Angles (Calibration)
open Anchor
open Restoration (R Rp single edgeX one_cont)
variable {n m k : ℕ} {P : GroupSystem n} {B : CoulombR12.IntervalBackground}
  {w : Coordinates.Range} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right}
  {i j : Fin n} {N M Y Z C H A D L κ ξ ψ ν ρ η μ χ δ σ ε Q W S u s t : ℝ}
  {x y : Pair} {z z' : PhasePoint}
  {V I : Type} {G : SimpleGraph V}

variable {Λ : Finset ℝ} {U₀ : Passages.Graph.Settings} {d m₀ : ℝ}

lemma measured (s₀ : Dates.Ready cal U₀ w.p Λ d m₀ P) (mp : 0 ≤ M)
    (wide : 2*w.p.lam ≤ μ) (off : ¬Passages.Marks.marked B.toVlasovBackground U₀.ψ e)
    (big : P.N^μ ≤ bulkWeight P B.T U₀.A e.left e.right) (ht : t ≤ P.t₁)
    (when' : P.N^(-U₀.ψ/100) ≤ Passages.Angles.primary e → t ∈ Dates.band e M) :
    ∃ F : Profile P e.left e.right, Peak cal e F M (U₀.ψ/1000) (pin t) ∧
      P.N^(-(1/3:ℝ)) ≤ F.Q := by
  have iso := s₀.actual.large e ((Real.rpow_le_rpow_of_exponent_le s₀.jump.one wide).trans
    (big.trans_eq (Passages.Graph.weight_eq s₀.setup s₀.stop U₀ e).symm))
  have g := s₀.facts e off iso
  obtain ⟨F,q,c,_,cq,a,b,z,_⟩ := s₀.cert e iso
  have h : F.Dscale = Passages.Angles.primary e := by rw [F.peak_eq,q];rfl
  have u : F.ss = Passages.Angles.secondary e (Passages.cell B.T B.L0) := by
    unfold Profile.ss
    rw [q,b]
    rfl
  refine ⟨F,⟨q,c,cq,a,b,z,?_,?_,mp,⟨le_max_right ..,max_le ht s₀.date.le⟩,?_⟩,
    (s₀.floor e).trans_eq q.symm⟩
  · rw [u]
    exact g.cap.trans (Real.rpow_le_one_of_one_le_of_nonpos s₀.jump.one (by linarith [U₀.pp]))
  · rw [h,u]
    exact g.product
  intro k
  exact Moments.band_pin q (when' ((Real.rpow_le_one_of_one_le_of_nonpos s₀.jump.one
    (by linarith [U₀.pp])).trans (k.le.trans_eq h)))

end
end CoulombR12.AnchorFlight
