import CoulombR12.RelativeDate.Price

/-! The pin volume bound in original coordinates, uniform in the relative speed and including negative pin dates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RelativeDate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Returns (Force Weights Threshold growth growth_pos growth_one Buffered)
open Returns.Chart (Twin gap gap_move record record_of_hit record_meas record_finite one_extra_dates)
attribute [local irreducible] Density.move Force.go
variable {a T D R r s t u q p Q M C d B τ c : ℝ}
    {n : ℕ} {P : Density T} {H G : Force T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {z : Twin} {F : FlowData a T}
open DatedForce (Visit Speed Screen delay delay_pos speed divide folded data)
variable {U L : ℝ}

open OrdinaryCost (nearby)
open Returns.Chart (multiplier)
variable {S : Threshold W (Initial.law F.extended)}

def Ready (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (d C B U τ : ℝ) (n : ℕ) :=
  Price F.toDensity (nearby F S τ n) d C B U τ n

theorem ready (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (h : Returns.returnCondition W F.toDensity)
    (dp : 0 < d) (cp : 0 < C) (bp : 0 < B) (up : 0 < U) (tp : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, Ready F S d C B U τ n := by
  obtain ⟨c,p,buf⟩ := Returns.layer_buffer S (Initial.initial_compact F) 3
  let D := Comparison.bound F c
  filter_upwards [priced h S dp D cp bp up tp p,Flight.room F S p tp 1]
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

open KeplerVolume (Sample)
lemma upper (b : Ready F S d C B U τ n) {E : Set Sample} {o : Bool}
    (u : H.cost ≤ 1) (rp : 0 < p) (l : p ≤ B) (ql : (n:ℝ)^(-(1:ℝ)) ≤ q) (qu : q ≤ Q)
    (e : ∀ x ∈ E, (data F.toDensity H o x,|x.2.1|) ∈
      Test F.toDensity H (nearby F S τ n) d (C*p) q (2*U*Q)) :
    volume E ≤ ENNReal.ofReal (2*unitBallVolumeR3*p^3*((n:ℝ)^τ*q^2*multiplier H q)*Q) := by
  refine ((folded F.origin.2 F.toDensity H o e).trans
    (mul_le_mul_right (b H u p q Q rp l ql qu) _)).trans_eq ?_
  rw [mul_assoc 2,mul_assoc 2,mul_assoc 2,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]

end
end CoulombR12.RelativeDate
