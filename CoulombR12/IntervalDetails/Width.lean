import CoulombR12.IntervalDetails.Speed

/-! Exact width N^(-2/5) and the prescribed date displacement. The reciprocal square law includes Q cubed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IntervalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates Sync
open Passages Passages.Angles
open Passages.Individual (Isolated)
open IntervalEvent (Hit)
open IntervalTail (span Costs)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {n : ℕ} {a T C Z d M v L α β ε s r t y χ δ ρ N Q q x H ψ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {e f : LocalEdge B} {p : LocalTestParams} {s₁ s₂ : ℝ}
    {J : Pins.Request n} (reg : Dates.Ready cal A w.p Λ d M B)
    (hit : Hit F A p s₁ s₂ e) (cost : Costs cal A p B.N)

variable (big : B.N^(-A.ψ/200) < (f.dStar A.Tbar).real univ)
  (adj : e.Adj f) (iso : Isolated F.base f A.ε)
  (off : ¬Marks.marked F.base A.ψ f) (read : Dates.Reading F.base A w f J d M t)

lemma reciprocal (G : Profile B f.left f.right) (q : G.Q = f.initialScale) :
    B.N * f.initialScale ^ 3 * primary f = (duration f ^ 2)⁻¹ := by
  rw [show primary f = G.Dscale by rw [G.peak_eq,q];rfl,← width_eq G q,←q]
  have np := B.hN
  have qp := G.hQ
  have pp := G.p_pos
  unfold Profile.h Profile.Dscale
  field_simp

include reg hit cost big adj iso in
theorem width (fee : coefficient cal A * Real.log B.N ≤ B.N^(A.ψ/200)) :
    duration f ≤ B.N^(-(2/5:ℝ)) := by
  have a := height reg cost big iso
  have l := speed reg hit big adj iso fee
  have np := B.hN
  obtain ⟨G,q,_⟩ := reg.cert f iso
  have qp := G.hQ.trans_eq q
  have lo := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 3)
    np.le) a (by positivity) (by positivity)
  rw [reciprocal G q,←Real.rpow_mul_natCast np.le,mul_assoc,←Real.rpow_add np] at lo
  have hp := G.h_pos.trans_eq (width_eq G q)
  apply le_of_sq_le_sq _ (by positivity)
  apply (inv_le_inv₀ (by positivity) (by positivity)).mp
  refine le_trans ?_ lo
  rw [←Real.rpow_mul_natCast np.le,←Real.rpow_neg np.le]
  have m := p.hlamStar_lt
  norm_num at m
  simp only [Nat.cast_ofNat]
  rw [mul_comm B.N,←Real.rpow_add_one np.ne']
  exact Real.rpow_le_rpow_of_exponent_le reg.jump.one (by linarith only [cost.psi,m])

include reg hit cost big adj iso read off in
lemma location (fee : coefficient cal A * Real.log B.N ≤ B.N^(A.ψ/200)) (u : d ≤ p.nu) :
    |t-centre f| ≤ span n p ∧ |t-centre f| ≤ B.N^(d-2/5) := by
  have j := read.usual (centred reg cost big off iso)
  have h := j.trans (mul_le_mul_of_nonneg_left (width reg hit cost big adj iso fee)
    (Real.rpow_nonneg B.hN.le _))
  rw [←Real.rpow_add B.hN,←sub_eq_add_neg] at h
  rw [←reg.size]
  exact ⟨h.trans (Real.rpow_le_rpow_of_exponent_le reg.jump.one
    (by linarith only [u,(IntervalTail.exp_bound p).1] : d-2/5 ≤ -p.nu)),h⟩

end
end CoulombR12.IntervalDetails
