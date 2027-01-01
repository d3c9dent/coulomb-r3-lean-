import CoulombR12.ConcentrationDetails.Raw
import CoulombR12.ProbeDetails.Occupation

/-! The exact finite dyadic partition of the cutoff domain. Boundaries belong to one shell only. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ShellDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open ProbeDetails ConcentrationDetails
open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D γ δ : ℝ} {i : Fin k} {X V : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]
variable {J : Set ℝ} {Y U : ℝ → R3}

def indices (R : ℝ) := Finset.range (probeShellK R + 1)

def window (s R : ℝ) (J : Set ℝ) (X V Y U : ℝ → R3) :=
  J ∩ probeSingleDomain X V Y U R s

def part (s R : ℝ) (J : Set ℝ) (X V Y U : ℝ → R3) (k : ℕ) :=
  J ∩ good s R (probeShellQ k) X V Y U

theorem sub (k : ℕ) : part s R J X V Y U k ⊆ window s R J X V Y U :=
  fun _ ht => ⟨ht.1,ht.2.1.1,ht.2.2⟩

theorem single {j k : ℕ} (h : t ∈ part s R J X V Y U j)
    (e : t ∈ part s R J X V Y U k) : j = k := by
  have anti : Antitone probeShellQ :=
    pow_right_anti₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have l (i r : ℕ) (a : t ∈ part s R J X V Y U i)
      (b : t ∈ part s R J X V Y U r) : r ≤ i := by
    by_contra! z
    have w := anti (show i+1 ≤ r from z)
    rw [probeShellQ_succ] at w
    exact (not_le_of_gt a.2.1.2.1) (b.2.1.2.2.trans w)
  exact (l _ _ e h).antisymm (l _ _ h e)

theorem partition (rp : 0 < R) (r₁ : R ≤ 1) (f : ℝ → ℝ) (t : ℝ) :
    (window s R J X V Y U).indicator f t =
      ∑ k ∈ indices R, (part s R J X V Y U k).indicator f t := by
  by_cases h : t ∈ window s R J X V Y U
  · obtain ⟨k,hk,a,b⟩ := probeShell_cover rp r₁ (probeB R V U t)
      ⟨probeB_ge_sqrt r₁ V U t,probeB_le_one R V U t⟩
    rw [probeShellQ_succ] at a
    have p : t ∈ part s R J X V Y U k := ⟨h.1,⟨h.2.1,a,b⟩,h.2.2⟩
    have m : k ∈ indices R := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    rw [Finset.sum_eq_single_of_mem k m,indicator_of_mem p,indicator_of_mem h]
    exact fun i _ ne => indicator_of_notMem (fun z => ne (single z p)) _
  rw [indicator_of_notMem h]
  exact (Finset.sum_eq_zero fun k _ => indicator_of_notMem (fun z => h (sub k z)) _).symm

end
end CoulombR12.ShellDetails
