import CoulombR12.Restore.Remainder

/-! Use the actual equations of motion to subtract the two residuals on any common subinterval. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restore
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment
open Restoration (dx dv err edgeX dy dw distE single kick edge_eq swap one_cont kick_le kick_cont
  vc xc move move_pair Stays arc_response multiplier apart inflate)
variable {n : ℕ} {P Q : GroupSystem n} {T : Twin P Q} {B : VlasovBackground}
    {a M d Z D Y C v σ L : ℝ} {k b : ℕ} {w : Coordinates.Range}
    {i₀ j₀ l : Fin n} {s t₀ u : ℝ} {e : Sym2 (Fin n)}
open Restoration (R Rp bulk_middle trace_middle row in_row self_out count_row)
open Passages Angles
variable {A η ε β : ℝ} {S : Finset (Fin n)} {H : Full n}

def fieldAt (B : VlasovBackground) (P : GroupSystem n) (i : Fin n) (u : ℝ) :=
  B.E u (P.x i u)

lemma fc (h : Physical P) (f : P.t₁ ≤ B.T) (i : Fin n) :
    ContinuousOn (fieldAt B P i) (Icc 0 P.t₁) :=
  B.hE_cont.comp (continuousOn_id.prodMk (one_x h i))
    (fun _ h => ⟨⟨h.1,h.2.trans f⟩,trivial⟩)

def unpaid (B : VlasovBackground) (P : GroupSystem n) (i : Fin n) (u : ℝ) :=
  P.v i u - P.v i 0 - ∫ t in (0:ℝ)..u, fieldAt B P i t

lemma from_zero (x : Actual B P) (h : i₀ ∉ S) (ht : u ∈ Icc 0 P.t₁) :
    unpaid B P i₀ u - (∑ j ∈ S, ∫ t in (0:ℝ)..u, single P i₀ j t) =
      bulkRemainderIntegral B P i₀ S u := by
  have ph := x.ph
  have b := x.stop
  obtain ⟨_,_,_,_,s₀,sys⟩ := x.sys
  have f := sys.2.2.2.1
  have m : u ∈ Icc 0 s₀ := ⟨ht.1,ht.2.trans_eq f⟩
  have arc := uIcc_subset_Icc (show (0:ℝ) ∈ Icc 0 s₀ from ⟨le_rfl,sys.1⟩) m
  have x₀ : uIcc 0 u ⊆ Icc 0 P.t₁ := uIcc_subset_Icc ⟨le_rfl,ph.nn⟩ ht
  have h₀ : unpaid B P i₀ u = bulkRemainderIntegral B P i₀ ∅ u := by
    let F := Finset.univ.filter (fun j => j ≠ i₀)
    have j : IntervalIntegrable (fun t => ∑ j ∈ F, bulkPairForce P i₀ j t) volume 0 u :=
      (intervalIntegrable_bulkPairForce_sum sys i₀ F (by simp [F])).mono_set
        (by rw [uIcc_of_le sys.1]; exact arc)
    have l := ((fc ph b i₀).mono x₀).intervalIntegrable (μ:=volume)
    unfold unpaid
    rw [physical_v_sub_eq sys i₀ ⟨le_rfl,sys.1⟩ m,← intervalIntegral.integral_sub j l]
    apply intervalIntegral.integral_congr
    intro t _
    simp [bulkRemainderIntegrand,fieldAt,F]
  have eq := bulkRemainderIntegral_eq_add_of_subset sys i₀ (Finset.empty_subset S) h m
  have same (j) : bulkPairForce P i₀ j = single P i₀ j := by
    funext t; unfold bulkPairForce single edgeX; rw [ph.size]
  have sub : S.filter (fun j => j ∉ (∅ : Finset (Fin n))) = S := by simp
  rw [sub] at eq
  simp_rw [same] at eq
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    ((one_cont ph i₀ j).mono x₀).intervalIntegrable)] at eq
  rw [h₀,eq,add_sub_cancel_right]

lemma individual (x : Actual B P) (m : Ready w B A η P) (h : i₀ ∉ S)
    (o : untouched w B A η P i₀ S) (bd : w.β ≤ η) (n1 : 1 ≤ (n:ℝ))
    (hs : s ∈ Icc 0 P.t₁) (hu : u ∈ Icc 0 P.t₁) :
    ‖P.v i₀ u - P.v i₀ s - (∫ r in s..u, fieldAt B P i₀ r) -
      ∑ j ∈ S, ∫ r in s..u, single P i₀ j r‖ ≤ 2*restFee w η n S.card := by
  have ph := x.ph
  have b := x.stop
  have arc {f : ℝ → R3} (c : ContinuousOn f (Icc 0 P.t₁)) :
      (∫ r in s..u, f r) = (∫ r in (0:ℝ)..u, f r) - ∫ r in (0:ℝ)..s, f r :=
    eq_sub_iff_add_eq'.mpr (intervalIntegral.integral_add_adjacent_intervals
      (c.mono (uIcc_subset_Icc ⟨le_rfl,ph.nn⟩ hs)).intervalIntegrable
      (c.mono (uIcc_subset_Icc hs hu)).intervalIntegrable)
  simp_rw [arc (fc ph b i₀),fun j => arc (one_cont ph i₀ j),Finset.sum_sub_distrib]
  rw [two_mul]
  have q := (norm_sub_le ..).trans (add_le_add (oneward x m h o bd n1 hu) (oneward x m h o bd n1 hs))
  rw [← from_zero x h hu,← from_zero x h hs] at q
  unfold unpaid at q
  convert q using 2
  abel

lemma sub_copies (x : Actual B P) (x' : Actual B Q)
    (m : Ready w B A η P) (m' : Ready w B A η Q) (h : i₀ ∉ S)
    (o : untouched w B A η P i₀ S) (o' : untouched w B A η Q i₀ S)
    (bd : w.β ≤ η) (n1 : 1 ≤ (n:ℝ))
    (hs : s ∈ common P Q) (hu : u ∈ common P Q) :
    ‖resid B P Q i₀ s u - (∑ j ∈ S, ∫ t in s..u, kick P Q i₀ j t)‖ ≤
      4 * restFee w η n S.card := by
  have a := x.ph
  have b := x'.ph
  have sp := (uIcc_subset_Icc hs hu).trans PinMoment.left
  have sq := (uIcc_subset_Icc hs hu).trans PinMoment.right
  have f := ((fc a x.stop i₀).mono sp).intervalIntegrable (μ:=volume)
  have g := ((fc b x'.stop i₀).mono sq).intervalIntegrable (μ:=volume)
  have law (j) : (∫ t in s..u, kick P Q i₀ j t) =
      (∫ t in s..u, single P i₀ j t) - ∫ t in s..u, single Q i₀ j t :=
    intervalIntegral.integral_sub ((one_cont a i₀ j).mono sp).intervalIntegrable
      ((one_cont b i₀ j).mono sq).intervalIntegrable
  have fe : (∫ t in s..u, bg B P Q i₀ t) =
      (∫ t in s..u, fieldAt B P i₀ t) - ∫ t in s..u, fieldAt B Q i₀ t :=
    intervalIntegral.integral_sub f g
  have d := (norm_sub_le ..).trans (add_le_add
    (individual x m h o bd n1 (PinMoment.left hs) (PinMoment.left hu))
    (individual x' m' h o' bd n1 (PinMoment.right hs) (PinMoment.right hu)))
  unfold resid dv
  simp_rw [fe,law,Finset.sum_sub_distrib]
  convert d using 1
  · congr 1; abel
  ring

lemma ordinary_charge (x : Actual B P) (m : Ready w B A η P) (ne : i₀ ≠ j₀)
    (h : bulkWeight P B.T A i₀ j₀ ≤ (n:ℝ)^η)
    (hs : s ∈ Icc 0 P.t₁) (hu : u ∈ Icc 0 P.t₁) :
    ‖∫ t in s..u, single P i₀ j₀ t‖ ≤ 2*R η n := by
  have ph := x.ph
  obtain ⟨_,_,_,_,s₀,sys⟩ := x.sys
  have e : single P i₀ j₀ = bulkPairForce P i₀ j₀ := by
    funext t; unfold bulkPairForce single edgeX; rw [ph.size]
  have a (v) (hv : v ∈ Icc 0 P.t₁) : ‖∫ t in (0:ℝ)..v, single P i₀ j₀ t‖ ≤ R η n := by
    rw [e]
    have q := norm_integral_bulkPairForce_sum_le sys i₀ {j₀} (by simpa using ne)
      hv.1 (hv.2.trans_eq sys.2.2.2.1)
    simp only [Finset.sum_singleton] at q
    exact q.trans (m.trace i₀ j₀ ne h v hv)
  have c := one_cont ph i₀ j₀
  rw [← intervalIntegral.integral_interval_sub_left
    (c.mono (uIcc_subset_Icc ⟨le_rfl,ph.nn⟩ hu)).intervalIntegrable
    (c.mono (uIcc_subset_Icc ⟨le_rfl,ph.nn⟩ hs)).intervalIntegrable,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (a u hu) (a s hs))

end
end CoulombR12.Restore
