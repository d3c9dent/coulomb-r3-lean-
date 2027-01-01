import CoulombR12.Propagation.Family

/-! Adapt ATG's channel and factorial bounds to the new repeated-edge estimate. -/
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
variable {r : Rules V} {J : Family V} {a b : V} {P : (⊤ : SimpleGraph V).Walk a b}
  {k : Kernel V} {s T C A c L U N ε α B Y : ℝ} {w : Sym2 V → ℝ} {R : ℕ}

lemma channel_sum (tr : Along r J P) (env : Multi r J k s C L U w)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (hu : 0 ≤ U) (hw : ∀ e, 0 ≤ w e)
    (hs : 0 ≤ s) (ht : s ≤ T) (R n j : ℕ) (B Y : ℝ≥0∞) :
    ∑ D ∈ channel r J R n j, fibreWeight D k s * price (atLimit r) B Y D ≤
      2 * ENNReal.ofReal (chargeFactor C L U T R n *
        (∑ D ∈ bags r J n j, ∏ e ∈ D, w e)) * (if limitHit r true n j then Y else B) := by
  have nn : 0 ≤ chargeFactor C L U T R n :=
    mul_nonneg (mul_nonneg (front_nn _ _ _ hu) (pow_nonneg (by unfold perEdge; positivity) _))
      (walkLn_nonneg _ _ (hs.trans ht))
  let f := fun D : Family V => ENNReal.ofReal (chargeFactor C L U T R n * ∏ e ∈ D, w e)
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun D _ => mul_nonneg nn
    (Finset.prod_nonneg fun e _ => hw e))]
  apply le_trans _ (mul_le_mul' (tr.channel_sum R n j f) le_rfl)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro D m
  rw [tr.terminal_price B Y m]
  apply mul_le_mul' _ le_rfl
  obtain ⟨mem,q⟩ := Finset.mem_filter.mp m
  have x : (outer r D).card = n := congrArg Prod.fst q
  have cost := support_cost tr (allowed_subset mem) env hc hl hu hw hs ht R
  rw [x] at cost
  exact cost

theorem band_cost (tr : Along r J P)
    (env : Multi r J k s C (2*(L*A*Real.log N)) U w)
    (hw : ∀ e, 0 ≤ w e) (bag : BagBound r J R N c ε α w)
    (fact : Factorials r.n R A c T C L N ε)
    (hc : 0 ≤ C) (hl : 0 < L) (hA : 0 < A) (hu : 0 ≤ U)
    (hs : 0 ≤ s) (ht : s ≤ T) (hn : 1 < N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hb : 0 ≤ B) (hy : 0 ≤ Y)
    (n : ℕ) (le : n ≤ r.n) (j : ℕ) (rj : j ≤ R - exteriorRank r.F r.H) :
    ∑ D ∈ channel r J R n j, fibreWeight D k s *
      price (atLimit r) (ENNReal.ofReal B) (ENNReal.ofReal Y) D ≤
        ENNReal.ofReal (2 * front C U T R * tranche B Y N ε) := by
  have np : 0 < N := by linarith
  have lp := Real.log_pos hn
  let W := 2*(L*A*Real.log N)
  have wp : 0 ≤ W := by unfold W; positivity
  have f0 := front_nn C T R hu
  have g0 : 0 ≤ chargeFactor C W U T R n := by
    unfold chargeFactor perEdge
    positivity [walkLn_nonneg R n (hs.trans ht)]
  have nn : 0 ≤ ∑ D ∈ bags r J n j, ∏ e ∈ D, w e :=
    Finset.sum_nonneg fun D _ => Finset.prod_nonneg fun e _ => hw e
  let z := if limitHit r true n j then Y else B
  have z0 : 0 ≤ z := by unfold z; split <;> assumption
  have eq : (if limitHit r true n j then ENNReal.ofReal Y else ENNReal.ofReal B) =
      ENNReal.ofReal z := by unfold z; split <;> rfl
  apply (channel_sum tr env hc wp hu hw hs ht R n j _ _).trans
  rw [eq,← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (mul_nonneg g0 nn))]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (bag n le j rj) g0) (by norm_num : (0:ℝ) ≤ 2)) z0)
  calc
    _ = 2 * front C U T R *
        ((perEdge C W ^ n * Real.exp (203*(n:ℝ)/c) * walkLn R n T) *
          N^rate r true ε α j * z) := by unfold chargeFactor; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (fact n le)
        (Real.rpow_nonneg np.le _)) z0).trans (branch_charge r hb hy hn he he1 ha n j)

theorem series (tr : Along r J P)
    (env : Multi r J k s C (2*(L*A*Real.log N)) U w)
    (hw : ∀ e, 0 ≤ w e) (bag : BagBound r J R N c ε α w)
    (fact : Factorials r.n R A c T C L N ε)
    (hc : 0 ≤ C) (hl : 0 < L) (hA : 0 < A) (hu : 0 ≤ U)
    (hs : 0 ≤ s) (ht : s ≤ T) (hn : 1 < N) (he : 0 < ε) (he1 : ε ≤ 1) (ha : 0 < α)
    (hb : 0 ≤ B) (hy : 0 ≤ Y) :
    totalWords (· ∈ permitted r J R) (atLimit r) (twice k) (ENNReal.ofReal B)
      (ENNReal.ofReal Y) s ≤ ENNReal.ofReal (overhead r.n R C U T * tranche B Y N ε) := by
  apply (by_support ..).trans
  rw [← Finset.sum_fiberwise_of_maps_to (s:=permitted r J R) (g:=band r) (t:=bands r R)
    (fun _ h => tr.band_mem h)]
  let M := 2 * front C U T R * tranche B Y N ε
  apply le_trans (b:=∑ _i ∈ bands r R, ENNReal.ofReal M)
  · apply Finset.sum_le_sum
    rintro ⟨n,j⟩ m
    obtain ⟨x,y⟩ := Finset.mem_product.mp m
    exact band_cost tr env hw bag fact hc hl hA hu hs ht hn he he1 ha hb hy n
      (Nat.le_of_lt_succ (Finset.mem_range.mp x)) j (Nat.le_of_lt_succ (Finset.mem_range.mp y))
  have np : 0 < N := by linarith
  have nn : 0 ≤ M := by unfold M tranche; positivity [front_nn C T R hu]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => nn)]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_const,nsmul_eq_mul,bands,Finset.card_product,Finset.card_range,Finset.card_range]
  have count : (((r.n+1)*(R-exteriorRank r.F r.H+1) : ℕ):ℝ) ≤
      ((r.n:ℝ)+1)*((R:ℝ)+1) := by
    push_cast
    gcongr
    exact Nat.sub_le _ _
  exact (mul_le_mul_of_nonneg_right count nn).trans_eq (by unfold M overhead; ring)

end
end CoulombR12.Propagation
