import CoulombR12.RawBridge.Density

/-! Integrating the singular velocity density against the reference pin law. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RawBridge
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 TreeVolume Section2.Particles Diagonal Orbit Coordinates
variable {N T R a A s p d t : ℝ} {z z' : PhasePoint}

theorem rough (hn : 3 ≤ N) (r : 1 ≤ R) (p : N⁻¹ ≤ boxScaleP0 N d) (a T : ℝ) :
    ∃ m : Measure R3, IsProbabilityMeasure m ∧ volume.withDensity (density N d R a T) ≤
      ENNReal.ofReal (FreePin.Z 1 (R+4)) • FreePin.ref a T (R+4) m := by
  have l := log_pos_of_three_le hn
  have h : 0 < N := by linarith
  have d₀ := boxScaleP0_pos (d:=d) h
  have r₁ : 1 ≤ R+4 := by linarith
  have g : volume.withDensity (density N d R a T) ≤ ENNReal.ofReal (Real.log N)⁻¹ •
      FreePin.ref a T (R+4) (FreePin.spatial (1/N) (FreePin.B (R+4))) := by
    have e := FreePin.compare (a:=a) (T:=T) (R:=R+4) (s:=1/N) (D:=(Real.log N)⁻¹)
      (E:=univ) MeasurableSet.univ id (MeasurePreserving.id volume) (density N d R a T)
    rw [Measure.restrict_univ,Measure.map_id] at e
    apply e
    intro j _ u
    by_cases b : j ∈ FreePin.box a T (R+4)
    · refine .inr ⟨b,?_⟩
      have z : max (1/N) ‖j.2.1‖ ≤ boxScaleP0 N d + ‖j.2.1‖ :=
        max_le (by rw [one_div]; linarith [norm_nonneg j.2.1]) (by linarith)
      have v := norm_pos_iff.mpr u
      simp only [id_eq,density,ite_eq_left b,FreePin.den,FreePin.rho]
      rw [← ENNReal.ofReal_inv_of_pos (by positivity),
        ←ENNReal.ofReal_mul (by positivity : 0 ≤ (max (1/N) ‖j.2.1‖ ^ 3)⁻¹),
        ←ENNReal.ofReal_mul (by positivity),mul_inv,mul_inv,mul_assoc]
      apply ENNReal.ofReal_le_ofReal
      gcongr
    exact .inl (by simp [density,b])
  have s : 1/N ≤ R+4 := ((div_le_one h).mpr (by linarith)).trans r₁
  have x := normalize_ref (by linarith : 0 < R+4) (inv_nonneg.mpr l.le)
    (FreePin.spatial_bound hn zero_lt_one r₁ s) g
  rwa [mul_comm (FreePin.Z ..),inv_mul_cancel_left₀ l.ne'] at x

lemma mass (hn : 3 ≤ N) (r : 1 ≤ R) (p : N⁻¹ ≤ boxScaleP0 N d)
    (ap : 0 < a) (tp : 0 < T) :
    volume.withDensity (density N d R a T) univ ≤
      ENNReal.ofReal (FreePin.Z 1 (R+4) * refCost a T (R+4)) := by
  obtain ⟨m,h,g⟩ := rough hn r p a T
  refine (g univ).trans ?_
  have z : 0 ≤ FreePin.Z 1 (R+4) :=
    add_nonneg unitBallVolumeR3_nonneg (FreePin.K_nn ..)
  rw [smul_apply,smul_eq_mul,ENNReal.ofReal_mul z]
  apply mul_le_mul_right
  exact ref_mass (by linarith) ap tp m

/-- Both bounds in (eq:roughdensity), with no logarithmic loss after
normalizing the spatial law, and rotation invariance. -/
theorem control (hn : 3 ≤ N) (r : 1 ≤ R) (p : N⁻¹ ≤ boxScaleP0 N d)
    (ap : 0 < a) (tp : 0 < T) :
    TreeVolume.Control a T (R+4) (FreePin.Z 1 (R+4) * refCost a T (R+4)) (FreePin.Z 1 (R+4))
      (volume.withDensity (density N d R a T)) :=
  ⟨mass hn r p ap tp,rough hn r p a T,
    invariant (measurable ..) (held N d R a T)⟩

end
end CoulombR12.RawBridge
