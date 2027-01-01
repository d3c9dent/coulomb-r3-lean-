import CoulombR12.ExteriorDetails.Indices

/-! The fixed size and rank contributions before absorbing the factorial weight, for positions and returns. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ExteriorDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 CoulombR3.Section3 Exterior
variable {V : Type} [Fintype V] {G : SimpleGraph V} {m k R n j l : ℕ}
    {M c B L ε N α η σ δ T C : ℝ} {H D : StampedSubgraph G (Fin m)}
    {F : Finset (Sym2 V)} {w : Sym2 V → ℝ}

/-- Keep B_n before taking either the size gain or the sum over n.
The input support masses are separate for each history. -/
theorem by_support {r : Rules V} (ret : Bool) (k : Kernel V) (s : ℝ)
    {P A : ℝ} (hn : 1 < N) (hp : 0 ≤ P) (hc : 0 ≤ C)
    (ha : 0 ≤ A) (ht : 0 ≤ T) (m : ℕ) (f g : Support V → ℝ)
    (ff : ∀ D, 0 ≤ f D) (gg : ∀ D, 0 ≤ g D)
    (word : ∀ D : Support V, D.Connected → D.edgeSet.Nonempty → D.edgeSet.ncard ≤ r.n →
      graphNullity D.spanningCoe ≤ R → wordSum r k s D m ≤
      ENNReal.ofReal (P * (C*A*Real.log N)^D.edgeSet.ncard * walkLn R D.edgeSet.ncard T *
        ((N^σ)⁻¹)^m * Real.sqrt (f D * g D)))
    (left : ∑ D ∈ slice r ret R n j, f D ≤ Real.exp (203*(n:ℝ)/c)*N^rate r ret ε α j)
    (right : ∑ D ∈ slice r ret R n j, g D ≤ Real.exp (203*(n:ℝ)/c)*N^rate r ret ε α j) :
    massWords r ret R n j k s m ≤ ENNReal.ofReal
      (P*extWeightB R C 1 A (Real.log N) c T n*N^(ε-m*σ) *
        if ret then if rankStop r ret j then N^(-20:ℝ) else N^(ε-α*j)
        else N^rankThreshold r.K r.δ j) := by
  have np := one_pos.trans hn
  have log := Real.log_pos hn
  have u := walkLn_nonneg R n ht
  have eq : N^rate r ret ε α j = N^ε *
      (if ret then if rankStop r ret j then N^(-20:ℝ) else N^(ε-α*j)
       else N^rankThreshold r.K r.δ j) := by
    unfold rate
    split_ifs <;> rw [←Real.rpow_add np] <;> congr 1
    ring
  have le : ∀ D ∈ slice r ret R n j, wordSum r k s D m ≤
      ENNReal.ofReal (P*(C*A*Real.log N)^n*walkLn R n T*((N^σ)⁻¹)^m*Real.sqrt (f D*g D)) := by
    intro D h
    obtain ⟨hD,e,_⟩ := Finset.mem_filter.mp h
    obtain ⟨con,ns,sz,_⟩ := (Finset.mem_filter.mp hD).2
    rw [←e]
    exact word D con ns sz (support_rank hD)
  unfold massWords
  apply le_trans (Finset.sum_le_sum le)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun D _ => by positivity),←Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (exterior_sqrt_sum _ f g ff gg left right) (by positivity :
    0 ≤ P*(C*A*Real.log N)^n*walkLn R n T*((N^σ)⁻¹)^m)).trans_eq ?_
  rw [eq,extWeightB,one_mul,Real.rpow_sub np ε ((m:ℝ)*σ),mul_comm (m:ℝ) σ,Real.rpow_mul np.le,
    Real.rpow_natCast,div_eq_mul_inv _ ((N^σ)^m),inv_pow]
  ring

end
end CoulombR12.ExteriorDetails
