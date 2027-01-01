import CoulombR12.LaunchCost.Box

/-! A uniform cost for every tolerance above N inverse, with two buffered occupied layers. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LaunchCost
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Background
open DatedPin (Pin factor)
open Returns (Weights Threshold Buffered returnCondition Subpower)
open MarkPins (enlarged)
variable {W : Weights} {a T t N H q p R C c A M D η L : ℝ} {F : FlowData a T}
  {S : Threshold W (Initial.law F.extended)} {n : ℕ}
  {Y : Set Pin} {u : Pin}
attribute [local irreducible] Density.move

def window (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (n : ℕ) (c L A C M D q p : ℝ) : Set Pin :=
  if L*p ≤ S.s n then
    {w | JumpPin.Launch F (Comparison.region F S c n 1) p q C M A w}
  else box T A D C q

def Capacity (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (n : ℕ) (c L A C M D η : ℝ) :=
  ∀ q p : ℝ, 0 < q → q ≤ 1 → (n:ℝ)^(-(1:ℝ)) ≤ p →
    volume (window F S n c L A C M D q p) ≤ ENNReal.ofReal ((n:ℝ)^η*q*p^2)

def Safe (F : FlowData a T) (S : Threshold W (Initial.law F.extended)) (c : ℝ) :=
  ∀ n, Buffered S c n (Comparison.region F S c n 2)

lemma safe (F : FlowData a T) (S : Threshold W (Initial.law F.extended)) :
    ∃ c, 0 < c ∧ Safe F S c := by
  obtain ⟨c,p,b⟩ := Returns.layer_buffer S (Initial.initial_compact F) 3
  exact ⟨c,p,fun n => b n 2 (by decide)⟩

theorem capacity (S : Threshold W (Initial.law F.extended)) (ret : returnCondition W F.toDensity)
    (D : ℝ) (ap : 0 ≤ A) (cp : 1 ≤ C) (mp : 0 ≤ M)
    (lp : 0 < L) (ep : 0 < η) (hp : 0 < c) (b : Safe F S c)
    (price : factor F C M ≤ c*L) :
    ∀ᶠ n : ℕ in atTop, Capacity F S n c L A C M D η := by
  let D₁ := Comparison.bound F c
  filter_upwards [JumpPin.volume_bound ret S D₁ cp ap mp ep one_pos hp,broad S D ap cp lp ep,
    eventually_gt_atTop 0] with n fee bulk np q p qp qu floor
  have pp := (Real.rpow_pos_of_pos (show 0 < (n:ℝ) by exact_mod_cast np) _).trans_le floor
  rw [window]
  split
  next narrow =>
    let K := Comparison.region F S c n 2
    have ck : IsCompact K := S.compact_layer (Initial.initial_compact F) n c 2
    have bk : K ⊆ closedBall 0 D₁ := fun x e => mem_closedBall_zero_iff.mpr
      ((Comparison.range F S hp n 2 (by decide)).bound x e)
    have o : enlarged (Comparison.region F S c n 1) (factor F C M*p) ⊆ K := by
      rintro z ⟨x,hx,g⟩
      have d : factor F C M*p ≤ c*S.s n := (mul_le_mul_of_nonneg_right price pp.le).trans
        (by rw [mul_assoc];gcongr)
      exact S.next_layer (j:=1) hx (g.trans d)
    exact fee K ck bk (b n) _ _ q o floor qp _ (fun _ h => h)
  next wide => exact bulk q p qp qu (le_of_not_ge wide)

end
end CoulombR12.LaunchCost
