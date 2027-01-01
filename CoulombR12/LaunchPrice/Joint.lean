import CoulombR12.LaunchPrice.Basic

/-! The full two-edge integral is already paid unless both bins are fine. Arbitrary short strips are also paid with both speeds large. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.LaunchPrice
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Initial (ud ud_pos)
variable {N M C K b p q r u v s t θ η μ δ α τ ι ψ L A S D E ε : ℝ}

open CoulombR3.Section2.Background
open FreeDwell (W)
variable {a T : ℝ} (F : FlowData a T) (i j : Bin N C) (x z : PhasePoint)

def charge := ∫⁻ y, W F C i.p i.q x y * W F C j.p j.q y z

lemma reverse : charge F i j x z = charge F j i z x := by
  apply lintegral_congr
  intro y
  rw [FreeDwell.reflects F C i.p i.q x y,FreeDwell.reflects F C j.p j.q y z,mul_comm]

lemma enough (n₁ : 1 ≤ N) (cp : 1 ≤ C)
    (e : (small j ∧ j.q ≤ i.q) ∨ (broad j ∧ cut N ≤ i.q)) :
    charge F i j x z ≤ ENNReal.ofReal (FreeDwell.full F C * pay N) := by
  have g : (j.p⁻¹)^2*j.q/i.q ≤ pay N :=
    e.elim (fun l => slow i j n₁ l.1 l.2) (fun l => large i j n₁ l.1 l.2)
  have p := FreeDwell.constant_pos F (zero_lt_one.trans_le cp)
  exact (FreeDwell.crudeW F x z cp i.pp i.qp j.pp j.qp j.up).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left g
      (mul_nonneg p.le (sub_nonneg.mpr (FreeDwell.ab F)))))

theorem alternatives (n₁ : 1 ≤ N) (cp : 1 ≤ C) :
    charge F i j x z ≤ ENNReal.ofReal (FreeDwell.full F C * pay N) ∨ fine i ∧ fine j := by
  rcases le_total i.q j.q with ij|ji
  · by_cases l : small i
    · rw [reverse]
      exact .inl (enough F j i z x n₁ cp (.inl ⟨l,ij⟩))
    have h := (not_le.mp l).le
    by_cases b : broad j
    · exact .inl (enough F i j x z n₁ cp (.inr ⟨b,h⟩))
    by_cases c : broad i
    · rw [reverse]
      exact .inl (enough F j i z x n₁ cp (.inr ⟨c,h.trans ij⟩))
    exact .inr ⟨⟨h,(not_le.mp c).le⟩,h.trans ij,(not_le.mp b).le⟩
  · by_cases l : small j
    · exact .inl (enough F i j x z n₁ cp (.inl ⟨l,ji⟩))
    have h := (not_le.mp l).le
    by_cases b : broad i
    · rw [reverse]
      exact .inl (enough F j i z x n₁ cp (.inr ⟨b,h⟩))
    by_cases c : broad j
    · exact .inl (enough F i j x z n₁ cp (.inr ⟨c,h.trans ji⟩))
    exact .inr ⟨⟨h.trans ji,(not_le.mp b).le⟩,h,(not_le.mp c).le⟩

lemma on_strip (n₁ : 1 ≤ N) (cp : 1 ≤ C) (fi : fine i)
    {I : Set ℝ} (sub : I ⊆ Icc (-a) T) (kn : 0 ≤ K)
    (len : volume I ≤ ENNReal.ofReal (K * (cut N)^2)) :
    (∫⁻ s in I, FreeDwell.inner F C i.p i.q j.p j.q x z s) ≤
      ENNReal.ofReal (FreeDwell.constant F C*K*pay N) := by
  have a₀ := FreeDwell.constant_pos F (zero_lt_one.trans_le cp)
  have p := i.qp
  have q := j.qp
  refine (FreeDwell.on_set F sub x z cp i.pp i.qp j.pp j.qp j.up).trans
    ((mul_le_mul_right len _).trans ?_)
  rw [←ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
    (strip i j n₁ fi.1) (show 0 ≤ FreeDwell.constant F C*K by positivity)))

end
end CoulombR12.LaunchPrice
