import CoulombR12.Propagation.Fixed

/-! A multicentre moment and a retained mass for each edge suffice for the ATG fixed-support estimate. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Propagation
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open Repeat Sync Reduction.Blocks Exterior Diagonal Repetition
variable {V : Type} [Fintype V] {J₀ : ℕ}

def Multi (r : Rules V) (J : Family V) (k : Kernel V) (s C L U : ℝ)
    (w : Sym2 V → ℝ) : Prop :=
  (∀ e, Measurable (k e)) ∧
  ∃ (j : ℕ) (c : Cells (Sym2 V) j),
    (∀ e ∈ J, extraMoment k c s e ≤ ENNReal.ofReal C) ∧
    (∀ e ∈ J, (∫⁻ t in Icc 0 s, adjusted c k e t) ≤ ENNReal.ofReal (coin r w L U e))

variable {r : Rules V} {J D : Family V} {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}
  {k : Kernel V} {s T C L U : ℝ} {w : Sym2 V → ℝ}

lemma support_raw (sub : D ⊆ J) (env : Multi r J k s C L U w)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (hu : 0 ≤ U) (hw : ∀ e, 0 ≤ w e)
    (hs : 0 ≤ s) (ht : s ≤ T) (R : ℕ) :
    fibreWeight D k s ≤ ENNReal.ofReal
      (2 * 2^D.card * (Real.exp (4*C))^D.card *
        ((∏ e ∈ D, coin r w L U e) * ((max 1 T)^R * walkLn R D.card T))) := by
  obtain ⟨mk,j,z,hz,hm⟩ := env
  have first (e) (h : e ∈ D) := hz e (sub h)
  have fin (e) (h : e ∈ D) := ne_of_lt ((first e h).trans_lt ENNReal.ofReal_lt_top)
  apply (repetition_bound D k mk s).trans
  apply (fixed D R (fun _ => True) (fun _ => True) k mk z hs ht fin).trans
  have nn := coin_pos hl hu hw r
  have cp : 0 ≤ ∏ e ∈ D, coin r w L U e := Finset.prod_nonneg (fun e _ => nn e)
  conv_rhs => rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul cp,ENNReal.ofReal_mul (by positivity),
                 ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
                 ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
  apply mul_le_mul'
  · apply mul_le_mul' le_rfl
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    intro e he
    have le := ENNReal.toReal_mono ENNReal.ofReal_ne_top (first e he)
    rw [ENNReal.toReal_ofReal hc] at le
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  apply mul_le_mul' _ le_rfl
  rw [ENNReal.ofReal_prod_of_nonneg (fun e _ => nn e),← Finset.prod_coe_sort D]
  exact Finset.prod_le_prod fun e _ => hm e.val (sub e.2)

theorem support_cost (tr : Along r J P) (sub : D ⊆ J) (env : Multi r J k s C L U w)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (hu : 0 ≤ U) (hw : ∀ e, 0 ≤ w e)
    (hs : 0 ≤ s) (ht : s ≤ T) (R : ℕ) :
    fibreWeight D k s ≤ ENNReal.ofReal
      (front C U T R * perEdge C L ^ (outer r D).card * walkLn R (outer r D).card T *
        ∏ e ∈ outer r D, w e) := by
  have hi := (Finset.card_le_card (Finset.inter_subset_inter sub
    (Finset.Subset.refl (edges r.H)))).trans tr.oneInternal
  have eq : D.card = (outer r D).card + (D ∩ edges r.H).card :=
    (Finset.card_sdiff_add_card_inter D (edges r.H)).symm
  apply (support_raw sub env hc hl hu hw hs ht (R+(D ∩ edges r.H).card)).trans
  rw [coin_prod,eq]
  exact ENNReal.ofReal_le_ofReal (price_algebra (hs.trans ht) hl hu (Finset.prod_nonneg (fun e _ => hw e)) hi)

end
end CoulombR12.Propagation
