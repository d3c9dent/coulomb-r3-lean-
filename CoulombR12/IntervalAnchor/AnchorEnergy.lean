import CoulombR3.Section3.AnchorEnergy
import CoulombR12.Convergence.Background
import CoulombR12.IntervalAnchor.AnchorForce
import CoulombR12.IntervalAnchor.AnchorTrajectory

/-! Generalization of the indicated arguments of CoulombR3.Section3.AnchorEnergy to the whole interval.
Only the Vlasov bounds and the free extension are used here. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : CoulombR12.IntervalBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}
variable {u v a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}
attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁' : PhasePoint}

def workOnInterval (B : CoulombR12.IntervalBackground) (t : ℝ) (x : Pair) :=
  inner ℝ x.1.2 (B.E t x.1.1) + inner ℝ x.2.2 (B.E t x.2.1)

structure DifferentialOnInterval (B : CoulombR12.IntervalBackground) (N : ℝ) (X : ℝ → Pair) (t : ℝ) : Prop where
  x₁ : HasDerivAt (fun s => (X s).1.1) (X t).1.2 t
  x₂ : HasDerivAt (fun s => (X s).2.1) (X t).2.2 t
  v₁ : HasDerivAt (fun s => (X s).1.2)
    (B.E t (X t).1.1 + pairForce N (sep (X t))) t
  v₂ : HasDerivAt (fun s => (X s).2.2)
    (B.E t (X t).2.1 - pairForce N (sep (X t))) t

lemma exact_atOnInterval (s : ℝ) (x : Pair) (h : t ∈ Icc 0 B.T)
    (l : ρ ≤ ‖sep (F.solveOnInterval B s x t)‖) : DifferentialOnInterval B N (F.solveOnInterval B s x) t := by
  have d := F.derivOnInterval s x h
  have a := (ContinuousLinearMap.fst ℝ PhasePoint PhasePoint).hasFDerivAt.comp_hasDerivAt t d
  have b := (ContinuousLinearMap.snd ℝ PhasePoint PhasePoint).hasFDerivAt.comp_hasDerivAt t d
  simp only [dynOnInterval,F.ok _ l,clock_eqOnInterval h] at a b
  exact ⟨(ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t a,
    (ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t b,
    (ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t a,
    (ContinuousLinearMap.snd ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t b⟩

private theorem reciprocal {d : ℝ → R3} {t : ℝ} (v : ℝ → R3)
    (hdt : HasDerivAt d (v t) t) (hnorm_pos : 0 < ‖d t‖) :
    HasDerivAt (fun s => ‖d s‖⁻¹) (-inner ℝ (v t) (coulombK (d t))) t := by
    have hnorm_sq : HasDerivAt (fun s => ‖d s‖ ^ 2) (2 * inner ℝ (d t) (v t)) t := by
      have h1 := hdt.inner ℝ hdt
      simp only [real_inner_self_eq_norm_sq] at h1
      convert h1 using 1
      rw [real_inner_comm (v t) (d t)]
      ring
    have hnorm : HasDerivAt (fun s => ‖d s‖) (‖d t‖⁻¹ * inner ℝ (d t) (v t)) t := by
      have hsqrt := Real.hasDerivAt_sqrt (ne_of_gt (pow_pos hnorm_pos 2))
      have hcomp := hsqrt.comp t hnorm_sq
      have heq : (Real.sqrt ∘ fun s => ‖d s‖ ^ 2) = fun s => ‖d s‖ := by
        funext s; exact Real.sqrt_sq (norm_nonneg (d s))
      rw [heq] at hcomp
      refine hcomp.congr_deriv ?_
      rw [Real.sqrt_sq (norm_nonneg (d t))]
      field_simp [ne_of_gt hnorm_pos]
    have hinv := hnorm.inv (ne_of_gt hnorm_pos)
    refine hinv.congr_deriv ?_
    unfold coulombK
    rw [real_inner_smul_right, real_inner_comm (v t)]
    field_simp [ne_of_gt hnorm_pos]

lemma energy_derivOnInterval (d : DifferentialOnInterval B N X t) (ne : 0 < ‖sep (X t)‖) :
    HasDerivAt (fun s => hamiltonian N (X s)) (workOnInterval B t (X t)) t := by
  have v := reciprocal (fun s => (X s).1.2 - (X s).2.2)
    (show HasDerivAt (fun s => sep (X s)) _ t from d.x₁.sub d.x₂) ne
  refine (((kinetic d.v₁).add (kinetic d.v₂)).add (v.const_mul N⁻¹)).congr_deriv ?_
  simp only [workOnInterval,pairForce,inner_add_right,inner_sub_right,real_inner_smul_right,inner_sub_left]
  ring

end
end CoulombR3.Section3.Anchor
