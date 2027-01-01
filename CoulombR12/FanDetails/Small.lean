import CoulombR12.FanDetails.Event

/-! When every selected test is small, each hit belongs to a short cell in one of the speed bins, even on a singleton prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.FanDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Fan
set_option synthInstance.maxSize 8192

open scoped Initial
variable {B : IntervalBackground} {s b R : ℝ} {X : ℝ → PhasePoint}

def shortCost (B : IntervalBackground) (R : ℝ) :=
  (2+R) * (B.Cf * ((4 * Real.pi / 3)^2) * C₃ B R^6)

theorem cells {Q : ℝ} (hs : s ≤ B.T) (hR : B.C0 + B.Emax ≤ R) (h : Track s b R X)
    (hb : 0 < b) (hq : Q ∈ Icc (Real.sqrt b) 1) :
    (Initial.law B).real (fanScaleHit B.toVlasovBackground (fun t => (X t).1)
      (fun t => (X t).2) s b Q (10+2*R) ∩
      {z | test B s b R X Q z < ENNReal.ofReal ((b^2)⁻¹)}) ≤
      shortCost B R * (b^3/Q) := by
  have rn : 0 ≤ R := by linarith [B.hC0,B.hEmax]
  obtain ⟨m,l,r,count,cell,cover⟩ := h.cut Q hq
  have ht := fan_short_cell_probability B.toVlasovBackground (trial B 1) 0
    (fun t => (X t).1) (fun t => (X t).2) hb ((Real.sqrt_pos.mpr hb).trans_le hq.1)
    (by linarith : 0 ≤ 10+2*R) (by norm_num : (0:ℝ) ≤ 3) hs count h.cont.snd h.integral
    l r cell cover
  exact ht.trans_eq (by unfold shortCost C₃; ring)

theorem small_open {ι : Type} [Fintype ι] (hs : s ≤ B.T) (hR : B.C0 + B.Emax ≤ R)
    (h : Track s b R X) (hb : 0 < b) (hb1 : b ≤ 1) (Q : ι → ℝ)
    (hq : ∀ a, Q a ∈ Icc (Real.sqrt b) 1)
    (cover : ∀ v ∈ Icc (Real.sqrt b) 1, ∃ a, Q a / 2 < v ∧ v ≤ Q a) :
    (Initial.law B).real {z | hits s b X (free B z) ∧ ∀ a, test B s b R X (Q a) z < ENNReal.ofReal ((b^2)⁻¹)} ≤ shortCost B R * ∑ a, b^3/Q a := by
  let E (a : ι) := fanScaleHit B.toVlasovBackground (fun t => (X t).1)
    (fun t => (X t).2) s b (Q a) (10+2*R) ∩
      {z | test B s b R X (Q a) z < ENNReal.ofReal ((b^2)⁻¹)}
  have rn : 0 ≤ R := by linarith [B.hC0,B.hEmax]
  rw [localized, Finset.mul_sum]
  refine (measureReal_mono (μ:=Initial.law B) (s₂:=⋃ a, E a) ?_).trans ((measureReal_iUnion_fintype_le E).trans
    (Finset.sum_le_sum fun a _ => cells hs hR h hb (hq a)))
  rintro z ⟨⟨⟨t,ht,hit⟩,tests⟩,hz⟩
  have w := fan_characteristic_speed_bound B.toVlasovBackground z hz (Icc_subset_Icc le_rfl hs ht)
  have v := (norm_sub_le (X t).2 (free B z t).2).trans
    (add_le_add (h.speed t ht) w)
  have a : speed b (X t) (free B z t) ∈ Icc (Real.sqrt b) 1 :=
    ⟨le_min (by simpa using Real.sqrt_le_sqrt hb1) (le_max_left ..),min_le_left ..⟩
  obtain ⟨i,lo,hi⟩ := cover _ a
  exact mem_iUnion.mpr ⟨i,⟨⟨t,ht,fan_hitScore_to_scale (z:=X t) (w:=free B z t) (b:=b)
    ((Real.sqrt_pos.mpr hb).trans_le (hq i).1) (max_le (by linarith) (by linarith only [v,hR]))
    lo hi hit⟩,tests i⟩⟩

theorem small {ι : Type} [Fintype ι] (hs : s ≤ B.T) (hR : B.C0 + B.Emax ≤ R)
    (h : Track s b R X) (hb : 0 < b) (hb1 : b ≤ 1) (Q : ι → ℝ)
    (hq : ∀ a, Q a ∈ Icc (Real.sqrt b) 1)
    (cover : ∀ v ∈ Icc (Real.sqrt b) 1, ∃ a, Q a / 2 < v ∧ v ≤ Q a) :
    (Initial.law B).real (low B s b R X Q) ≤ shortCost B R * ∑ a, b^3/Q a := by
  apply le_trans _ (small_open hs hR h hb hb1 Q hq cover)
  refine measureReal_mono ?_
  rintro z ⟨⟨t,ht,hit⟩,tests⟩
  exact ⟨⟨t,ht,by linarith only [hit,hb]⟩,tests⟩

end
end CoulombR12.FanDetails
