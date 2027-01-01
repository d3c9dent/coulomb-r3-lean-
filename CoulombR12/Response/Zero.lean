import CoulombR12.Response.Block

/-! The complete reference bound with an unreduced exponent. -/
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

variable {k : ℕ} {R : ℝ} {y : PhasePoint}


theorem paired_bound (hu : u ∈ common P Q) (i : H.verts) (hx : ‖x‖ ≤ 1)
    (hs : 1 ≤ (n:ℝ)^(6*ε)) (hb : 1 ≤ (n:ℝ)^(6*ε+3*ν))
    (k : ℕ) (j : H.verts) (a : Layout.paired M j) (l : (past M d j).card ≤ k)
    (t : ℝ) (ht : t ∈ common P Q) :
    ‖rz T L M u i x t j‖ ≤ ((n:ℝ)^(6*ε) * (n:ℝ)^(6*ε+3*ν))^k := by
  let S := (n:ℝ)^(6*ε)
  let R := (n:ℝ)^(6*ε+3*ν)
  have sp : 0 < S := zero_lt_one.trans_le hs
  have rp : 0 < R := zero_lt_one.trans_le hb
  have c : 1 ≤ S*R := one_le_mul_of_one_le_of_one_le hs hb
  induction k generalizing j t with
  | zero => exact ((past_pos d a).not_ge l).elim
  | succ k ih =>
    obtain ⟨b,h⟩ := a
    have hi : 1 ≤ (S*R)^k := one_le_pow₀ c
    rw [pow_succ]
    by_cases s : M.Reachable i j
    · apply (g.block_direct hu ht h s hx).trans
      exact (le_mul_of_one_le_left rp.le hs).trans (le_mul_of_one_le_left (by positivity) hi)
    apply (g.block_copy hu ht h s x).trans
    rw [show (S*R)^k * (S*R) = R * (S*(S*R)^k) by ring]
    apply mul_le_mul_of_nonneg_left _ rp.le
    have reg := T.ref_reg g.rooted g.fit
    by_cases v : Shut M j (L.column T.ha (T.ref M) u i x (L.anchor j))
    · unfold rz; rw [v _ .rfl,norm_zero]; positivity
    obtain ⟨q,p,m,r,_,e,_⟩ := g.rooted.predecessor g.fit reg u i x v
    have less := (g.rooted.past_lt ⟨b,h⟩ m r e).trans_le l
    unfold rz
    rw [g.rooted.copy g.fit reg r.symm e]
    exact g.all_blocks hu i hx hi hs ih p (Nat.le_of_lt_succ less) (g.shape j)

theorem Gzero {G : ℕ} (h : (edges M).card ≤ G) (he : 0 ≤ ε) (hv : 0 ≤ ν) :
    L.Bound T.ha (T.ref M) ((n:ℝ)^(6*ε*(2*(G:ℝ)+1)+3*ν*G)) := by
  have n3 := T.size
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have s : 1 ≤ (n:ℝ)^(6*ε) := Real.one_le_rpow hn (by positivity)
  have b : 1 ≤ (n:ℝ)^(6*ε+3*ν) := Real.one_le_rpow hn (by positivity)
  refine ⟨by positivity,?_⟩
  intro u hu i x hx t ht j
  have m := Ioo_subset_Icc_self hu.1
  have e := g.all_blocks m i hx (one_le_pow₀ (n:=G) (one_le_mul_of_one_le_of_one_le s b)) s
    (g.paired_bound m i hx s b G) j ((full_past M d j).trans h) ht
  refine e.trans_eq ?_
  have np : 0 < (n:ℝ) := by linarith
  rw [← Real.rpow_add np,← Real.rpow_mul_natCast np.le,← Real.rpow_add np]
  congr 1
  ring

end Scheme

end
end CoulombR12.Response
