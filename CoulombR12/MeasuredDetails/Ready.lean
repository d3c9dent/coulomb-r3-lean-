import CoulombR12.MeasuredDetails.Scale

/-! The same nested launch sets work uniformly for all forces up to the chosen impulse bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.MeasuredDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section2.Background
open Passages Returns
open KeplerVolume (Sample clock)
open TreeVolume (pre)
open DatedForce (data launch phases arrange)
open Returns.Chart (gap multiplier)
variable {T a t p q Q d N A v C : ℝ} {P : Density T} {H : Force T}
    {K : Set PhasePoint} {o : Bool} {x y u z : R3}

open DatedForce (Visit Speed delay delay_pos divide folded)
open RelativeDate (Test occupancy)
open Returns.Chart (one_extra_dates multiplier_pos multiplier_le)
attribute [local irreducible] Density.move Force.go
variable {D R B τ c U J L δ : ℝ} {n : ℕ} {W : Weights} {μ : Measure PhasePoint}
  {F : FlowData a T}

open OrdinaryCost (nearby)
variable {S : Threshold W (Initial.law F.extended)}

def Ready (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (d C B U τ δ J : ℝ) (n : ℕ) :=
  Price F.toDensity (nearby F S τ n) d C B U τ δ J n

theorem ready (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (h : Returns.returnCondition W F.toDensity)
    (dp : 0 < d) (cp : 0 < C) (bp : 0 < B) (up : 0 < U) (tp : 0 < τ) (dl : 0 < δ) (jp : 0 < J) :
    ∀ᶠ n : ℕ in atTop, Ready F S d C B U τ δ J n := by
  obtain ⟨c,p,buf⟩ := Returns.layer_buffer S (Initial.initial_compact F) 3
  let D := Comparison.bound F c
  filter_upwards [priced h S dp D cp bp up tp p dl jp,Flight.room F S p tp 1]
    with n b u H v r q Q rp l t y
  let K := Comparison.region F S c n 1
  have ck : IsCompact K := S.compact_layer (Initial.initial_compact F) n c 1
  have bk : K ⊆ closedBall (0:PhasePoint) D := fun x e => mem_closedBall_zero_iff.mpr
    ((Comparison.range F S p n 1 (by decide)).bound x e)
  have bf : Buffered S c n K := buf n 1 (by decide)
  have s : nearby F S τ n ⊆ K := by
    rintro z ⟨x,hx,w⟩
    rw [one_mul] at u
    exact S.next_layer (j:=0) (by rw [S.start_layer];exact hx) (w.trans u)
  refine le_trans (measure_mono ?_) (b K ck bk bf H v r q Q rp l t y)
  exact fun _ e => ⟨⟨s e.1.1,s e.1.2.1,e.1.2.2⟩,e.2⟩

lemma upper (b : Ready F S d C B U τ δ J n) {E : Set Sample} {o : Bool}
    (u : H.cost ≤ J) (rp : 0 < p) (l : p ≤ B) (ql : (n:ℝ)^(-δ) ≤ q) (qu : q ≤ Q)
    (e : ∀ x ∈ E, (data F.toDensity H o x,|x.2.1|) ∈
      RelativeDate.Test F.toDensity H (nearby F S τ n) d (C*p) q (2*U*Q)) :
    volume E ≤ ENNReal.ofReal (2*unitBallVolumeR3*p^3*((n:ℝ)^τ*q^2*multiplier H q)*Q) := by
  refine ((folded F.origin.2 F.toDensity H o e).trans
    (mul_le_mul_right (b H u p q Q rp l ql qu) _)).trans_eq ?_
  rw [mul_assoc 2,mul_assoc 2,mul_assoc 2,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]


end
end CoulombR12.MeasuredDetails
