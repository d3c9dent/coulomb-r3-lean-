import CoulombR12.Response.Single

/-! Direct and copied responses on a paired block. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Response
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Exterior Reduction.Blocks PinMoment Layout
variable {n : ℕ} {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {τ : Pins.Times n}
    {M : SimpleGraph H.verts} {L : Layout H.verts} {d : H.verts → ℕ}
    {C B ε ν : ℝ} {i j l p : H.verts} {t u : ℝ} {x : R3} {χ : Sym2 (Fin n) → Prop}

namespace Scheme
variable (g : Scheme T H L M d τ C B ε ν χ)
include g

lemma block_step (h : M.Adj j l) (r : Trip (duration P Q)) (z : State n) :
    ‖step T.ha (T.ref M) r.dst r.src z j‖ ≤ (n:ℝ)^(6*ε+3*ν) * max ‖z j‖ ‖z l‖ := by
  have inc : H.Adj j l := (g.rooted.joins h).elim (fun e => (g.move e).symm) (fun e => g.move e)
  obtain ⟨⟨R,tr,_⟩,b⟩ := g.prop.pair j l inc (g.pairs h) r T.field T.field (T.raw _) (T.raw _)
  have n := R.le_of_opNorm_le (b R tr).2 (Twin.double j l z)
  rw [← T.joint_step g.rooted.mt h tr,double_bound,double_bound] at n
  exact (le_max_left ..).trans n

lemma block_direct (hu : u ∈ common P Q) (ht : t ∈ common P Q)
    (h : M.Adj j l) (same : M.Reachable i j) (hx : ‖x‖ ≤ 1) :
    ‖rz T L M u i x t j‖ ≤ (n:ℝ)^(6*ε+3*ν) := by
  have reg := T.ref_reg g.rooted g.fit
  unfold rz
  rw [g.rooted.cross g.fit reg (T.isolated M) hu i x same ht,norm_smul,Real.norm_eq_abs]
  apply (mul_le_of_le_one_left (norm_nonneg _) (jump_unit ..)).trans
  apply (g.block_step h ⟨u,t,hu,ht⟩ (fire i x)).trans
  have f (v : H.verts) : ‖fire i x v‖ ≤ 1 :=
    (norm_le_pi_norm _ v.val).trans ((norm_fire ..).trans hx)
  exact mul_le_of_le_one_right (by positivity) (max_le (f j) (f l))

lemma block_copy (hu : u ∈ common P Q) (ht : t ∈ common P Q)
    (h : M.Adj j l) (ne : ¬M.Reachable i j) (x : R3) :
    ‖rz T L M u i x t j‖ ≤ (n:ℝ)^(6*ε+3*ν)*‖rz T L M u i x (L.anchor j) j‖ := by
  have reg := T.ref_reg g.rooted g.fit
  unfold rz
  rw [Layout.without (T.isolated M) i j (fun r => ne r.symm) u x (g.shape j) ht hu]
  have b := g.block_step h ⟨L.anchor j,t,g.shape j,ht⟩ (L.column T.ha (T.ref M) u i x (L.anchor j))
  rw [← g.rooted.together g.fit reg h.reachable,max_self] at b
  exact b

end Scheme

end
end CoulombR12.Response
