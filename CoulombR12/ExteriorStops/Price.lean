import CoulombR12.ExteriorStops.Finished

/-! The stopped portions at given n, j and m carry the same Bₙ. For large return rank give both the ordinary exponent and the improved one. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.ExteriorStops
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 SimpleGraph CoulombR3.Section1 CoulombR3.Section3 Exterior
variable {V : Type} [Fintype V] {m R n j l : ℕ}
    {c ε N α σ T C : ℝ} {r : Rules V} {ret : Bool} {W : FullWalk V (l+1)}
set_option synthInstance.maxSize 8192

theorem cost (q : Ready r R) (ret : Bool) (k : Kernel V) (s : ℝ)
    {P A C₉ : ℝ} (h9 : 0 ≤ C₉) (hn : 1 < N) (hp : 0 ≤ P) (hc : 0 ≤ C)
    (ha : 0 ≤ A) (ht : 0 ≤ T) (m : ℕ) (f g : Support V → ℝ)
    (ff : ∀ D, 0 ≤ f D) (gg : ∀ D, 0 ≤ g D)
    (word : ∀ D : Support V, D.Connected → D.edgeSet.Nonempty → D.edgeSet.ncard ≤ r.n →
      graphNullity D.spanningCoe ≤ R → wordSum r k s D m ≤
      ENNReal.ofReal (P * (C*A*Real.log N)^D.edgeSet.ncard * walkLn R D.edgeSet.ncard (C₉*T) *
        ((N^σ)⁻¹)^m * Real.sqrt (f D * g D)))
    (left : ∑ D ∈ slice r ret R n j, f D ≤ Real.exp (203*(n:ℝ)/c)*N^rate r ret ε α j)
    (right : ∑ D ∈ slice r ret R n j, g D ≤ Real.exp (203*(n:ℝ)/c)*N^rate r ret ε α j)
    (he : 0 ≤ ε) (hal : 0 ≤ α) (har : α*R < 1) (hj : j ≤ R) :
    let fee := P*extWeightB R C C₉ A (Real.log N) c T n * N^(ε-m*σ)
    weight r ret n j m k s ≤ ENNReal.ofReal
        (fee * if ret then N^(ε-α*j) else N^rankThreshold r.K r.δ j) ∧
    (ret = true → rankThreshold r.K r.δ (exteriorRank r.F r.H+j) ≤ -60 →
      weight r ret n j m k s ≤ ENNReal.ofReal (fee * N^(-20:ℝ))) := by
  intro fee
  have x := (all_lengths (ret:=ret) q k s n j m).trans
    (ExteriorDetails.by_support ret k s hn hp hc ha (mul_nonneg h9 ht) m f g ff gg word left right)
  have eq : extWeightB R C 1 A (Real.log N) c (C₉*T) n =
      extWeightB R C C₉ A (Real.log N) c T n := by simp only [extWeightB,one_mul]
  rw [eq] at x
  cases ret with
  | false => exact ⟨x,fun e => by contradiction⟩
  | true =>
    by_cases u : rankThreshold r.K r.δ (exteriorRank r.F r.H+j) ≤ -60
    · simp only [rankStop,base,↓reduceIte,u] at x
      refine ⟨x.trans (ENNReal.ofReal_le_ofReal ?_),fun _ _ => x⟩
      have pp := extWeightB_nonneg (c:=c) R hc h9 ha (Real.log_pos hn).le ht n
      have lo : 0 ≤ fee := by unfold fee; positivity [one_pos.trans hn]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn.le ?_) lo
      linarith [mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ R by exact_mod_cast hj) hal]
    · simp only [rankStop,base,↓reduceIte,u] at x
      exact ⟨x,fun _ a => (u a).elim⟩

end
end CoulombR12.ExteriorStops
