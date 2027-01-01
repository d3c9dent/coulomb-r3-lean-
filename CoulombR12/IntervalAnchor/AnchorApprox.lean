import CoulombR3.Section3.AnchorApprox
import CoulombR12.Convergence.Background

/-! Generalization of the indicated arguments of CoulombR3.Section3.AnchorApprox to the whole interval.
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
variable {i₀ j₀ : Fin n} {e : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {Y₀ Q O D' H₁ τ δ₁ : ℝ} {z₀ : R3}
variable {Z₁ Z₂ : ℝ → Pair} {I₁ : Set ℝ} {z₁ : R3} {Δ : ℝ}

def externalOnInterval (B : CoulombR12.IntervalBackground) (t : ℝ) (z : PhasePoint) : PhasePoint :=
  (B.E t z.1,B.E t z.2)

def driftOnInterval (B : CoulombR12.IntervalBackground) (N t : ℝ) (x : Pair) : PhasePoint :=
  externalOnInterval B t (pos x) + (pairForce N (sep x), -pairForce N (sep x))

def strengthOnInterval (B : CoulombR12.IntervalBackground) (N : ℝ) (x : Pair) := B.L0 + 36*(N*‖sep x‖^3)⁻¹

lemma external_lipOnInterval (B : CoulombR12.IntervalBackground) (t : ℝ) (x y : PhasePoint) :
    ‖externalOnInterval B t x - externalOnInterval B t y‖ ≤ B.L0*‖x-y‖ :=
  max_le ((B.hE_lip_global ..).trans (mul_le_mul_of_nonneg_left (norm_fst_le (x-y)) B.hL0))
    ((B.hE_lip_global ..).trans (mul_le_mul_of_nonneg_left (norm_snd_le (x-y)) B.hL0))

lemma drift_lipOnInterval (p : 0 < N) (nz : 0 < ‖sep y‖)
    (l : ‖sep x-sep y‖ ≤ ‖sep y‖/2) (B : CoulombR12.IntervalBackground) (t : ℝ) :
    ‖driftOnInterval B N t x - driftOnInterval B N t y‖ ≤ strengthOnInterval B N y * ‖pos x-pos y‖ := by
  have b : ‖sep y‖/2 ≤ ‖sep x‖ := by
    rw [norm_sub_rev] at l
    linarith [norm_le_norm_sub_add (sep y) (sep x)]
  have a : 0 < ‖sep x‖ := (by positivity : 0 < ‖sep y‖/2).trans_le b
  have q : (N*‖sep x‖^3)⁻¹ ≤ 8*(N*‖sep y‖^3)⁻¹ := by
    refine (inv_anti₀ (by positivity : 0 < N*(‖sep y‖/2)^3) (by gcongr)).trans_eq ?_
    field_simp; norm_num
  have m : secantKernel 2 N ‖sep x‖ ‖sep y‖ ≤ 18*(N*‖sep y‖^3)⁻¹ :=
    (amgm p a nz).trans (by linarith only [q])
  rw [driftOnInterval,driftOnInterval,add_sub_add_comm,strengthOnInterval,add_mul]
  refine (norm_add_le ..).trans (add_le_add (external_lipOnInterval ..) ?_)
  simp only [Prod.mk_sub_mk,neg_sub_neg,Prod.norm_def,norm_sub_rev (pairForce N (sep y)),max_self]
  rw [pairForce,pairForce,← smul_sub]
  refine (norm_coulombK_sub_le p (norm_pos_iff.mp a) (norm_pos_iff.mp nz)).trans ?_
  exact (mul_le_mul m (sep_dist x y) (norm_nonneg _) (by positivity)).trans_eq (by rw [Prod.norm_def];ring)

structure ApproxOnInterval (B : CoulombR12.IntervalBackground) (N T Y : ℝ) (Z : ℝ → Pair) : Prop where
  c : ContinuousOn Z (Icc 0 T)
  fit : T ≤ B.T
  nz : ∀ u ∈ Icc 0 T, 0 < ‖sep (Z u)‖
  dx : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, pos (Z v)-pos (Z u) = ∫ w in u..v, speed (Z w)
  dv : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T,
    ‖speed (Z v)-speed (Z u) - ∫ w in u..v, driftOnInterval B N w (Z w)‖ ≤ Y

end
end CoulombR3.Section3.Anchor
