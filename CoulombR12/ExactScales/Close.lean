import CoulombR12.ExactScales.Group
import CoulombR3.Section3.CoarseHit

/-! The same point of the physical prefix meets both inequalities in eq:closeb. The group reduction is that of Fan.Present. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExactScales
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open Fan
variable {N x y a b c p q r s d h u j α δ : ℝ}

theorem closeb (B : VlasovBackground) (A₀ : ℝ) (hA₀ : 0 < A₀)
    (kmax : ℕ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
      {S : CharacteristicSample B N Ω} {ω : Ω} {s : ℝ} {P : GroupSystem N}
      {G : SimpleGraph (Fin N)},
      N₀ ≤ N → IsPhysicalSystem B S ω s P →
      (∀ U, IsUnionOfOneOrTwoStrongComponents G U → FormsBulkTestGroupOn B P s kmax U) →
      ∀ i j : Fin N, i ≠ j →
        (N : ℝ) ^ (-α₀) ≤ bulkWeight P B.T A₀ i j →
        ∃ t ∈ Icc (0 : ℝ) s, P.r i j t * P.qScale i j t ≤ (N:ℝ)^(-(1/2:ℝ)+α₀) ∧
          P.r i j t ≤ (N:ℝ)^(-(1/5:ℝ)) := by
  obtain ⟨M, _, hhit⟩ := group_hit kmax B.L0 1 B.C0 B.Emax A₀
    B.hL0 zero_le_one (by linarith [B.hC0]) B.hEmax hA₀
  refine ⟨max 3 ⌈M⌉₊, le_max_left _ _, ?_⟩
  intro N Ω _ S ω s P G hN hP hgroups i j hij hw
  obtain ⟨hs0, hsT, ht0P, ht1P, hPN, _, hcls, _⟩ := hP
  let U := bulkStrongComponent G i ∪ bulkStrongComponent G j
  obtain ⟨m, e, TG, _, hm, hmem, ht0, ht1, hNtg, hL, hC, hE, hG, hclstg,
    hx, hv, _, _⟩ := hgroups U ⟨i, j, rfl⟩
  obtain ⟨a, rfl⟩ := (hmem i).mp (Finset.mem_union_left _ (self_mem_bulkStrongComponent G i))
  obtain ⟨b, rfl⟩ := (hmem j).mp (Finset.mem_union_right _ (self_mem_bulkStrongComponent G j))
  have hab : a ≠ b := fun hab => hij (congrArg e hab)
  have hsim : TG.sim a b := ⟨by rw [hclstg], hab⟩
  have hsimP : P.sim (e a) (e b) := ⟨by rw [hcls], hij⟩
  have hxP (k : Fin m) (t : ℝ) (ht : t ∈ Icc 0 P.t₁) :
      P.x (e k) t = TG.x k t := (hx k t (by simpa only [ht1P] using ht)).symm
  have hvP (k : Fin m) (t : ℝ) (ht : t ∈ Icc 0 P.t₁) :
      P.v (e k) t = TG.v k t := (hv k t (by simpa only [ht1P] using ht)).symm
  have hsep : ∀ t ∈ Icc 0 TG.t₁, 0 < TG.toGroupSystem.r a b t := by
    intro t ht
    exact TG.hsep a b hsim.1 hsim.2 t (by simpa only [GroupSystem.J, ht0] using ht)
  have h3 : 3 ≤ P.N := by rw [hPN]; exact_mod_cast le_trans (le_max_left _ _) hN
  have hle := GroupSystem.totalWeight_le_of_agree P TG.toGroupSystem (e a) (e b) a b
    hNtg.symm (hxP a) (hxP b) (hvP a) (hvP b) ht0P ht0 (by rw [ht1P, ht1])
    h3 B.T A₀ B.hT hA₀ hsimP hsim hsep
  have hlarge : M ≤ TG.N := by
    rw [hNtg, hPN]
    exact (Nat.le_ceil M).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hW : TG.N ^ (-α₀) ≤ TG.totalWeight a b B.T A₀ := by
    rw [hNtg, hPN]
    exact hw.trans hle
  obtain ⟨t, ht, hrt⟩ := hhit m hm TG hL hG hC hE a b hsim B.T (by linarith [B.hT])
    (ht1 ▸ hsT) hlarge hW
  have ht' : t ∈ Icc 0 s := by simpa only [GroupSystem.J, ht0, ht1] using ht
  have hr : TG.r a b t = P.r (e a) (e b) t := by
    change ‖TG.x a t - TG.x b t‖ = _
    rw [hx a t ht', hx b t ht']
    rfl
  have hq : TG.qScale a b t = P.qScale (e a) (e b) t := by
    unfold TestGroup.qScale GroupSystem.qScale TestGroup.vRel GroupSystem.vRel
    rw [hr, hv a t ht', hv b t ht', hNtg]
  rw [hr,hq,hNtg,hPN] at hrt
  have n : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  refine ⟨t,ht',hrt,CoulombR3.Section3.TreeVolume.small_dist P (e a) (e b) t n (hrt.trans ?_)⟩
  unfold target CoulombR3.Section3.TreeVolume.here
  rw [←Real.rpow_natCast,←Real.rpow_mul (zero_le_one.trans n)]
  apply Real.rpow_le_rpow_of_exponent_le n
  norm_num [α₀,β₀,γ₀]

end
end CoulombR12.ExactScales
